module

import Mathlib
import Lean

/-!
# Check all axiom dependencies at the boundary with Mathlib

No dynamics, growth or vendored module is imported into the environment
used by this test. Read their *private* declaration tables as data.
For every safe declaration, inspect both its type and its value. Every
constant referenced must be another safe declaration in the same graph
or belong to the base environment. For every reference crossing to the
base, run Lean's axiom collector. This also checks private helpers and
auxiliary results not used in any of the displayed theorems.
-/

open Lean Elab Command
namespace BoundaryAudit
meta section

def families : List Name :=
  [`OneSided, `SmoothDynamics, `PaperLib, `TauCeti, `OAI, `Gromov]

structure Db where
  seen : NameSet := {}
  rows : Array (Name × ConstantInfo) := #[]
  entries : Std.HashMap Name (Name × ConstantInfo) := {}

partial def load (ref : IO.Ref Db) (m : Name) : IO Unit := do
  unless families.any (fun p ↦ p.isPrefixOf m) do return
  if (← ref.get).seen.contains m then return
  ref.modify fun db ↦ { db with seen := db.seen.insert m }
  let f ← findOLean m
  let mut files := #[f]
  for level in [OLeanLevel.server, OLeanLevel.private] do
    let file := level.adjustFileName f
    if ← file.pathExists then files := files.push file
  let parts ← readModuleDataParts files
  if h : parts.size = 0 then throw <| IO.userError s!"missing module {m}" else
  if parts[0].1.isModule && parts.size != 3 then
    throw <| IO.userError s!"missing private or server olean for {m}"
  for imp in parts[0].1.imports do load ref imp.module
  let data := parts[parts.size - 1].1
  if data.constNames.size != data.constants.size then
    throw <| IO.userError s!"mismatched declaration table {m}"
  for n in data.constNames, ci in data.constants do
    ref.modify fun db ↦ { db with entries := db.entries.insert n (m,ci), rows := db.rows.push (m,ci) }



set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let ref ← IO.mkRef ({} : Db)
  load ref `OneSided
  let db ← ref.get
  let mut ext : NameSet := {}
  let mut checked : Nat := 0
  let mut thms : Nat := 0
  let mut skipped : Nat := 0
  let mut groups : Nat := 0
  let mut previous : Std.HashMap Name (Name × ConstantInfo) := {}
  let mut same : Nat := 0
  let mut fresh : Nat := 0
  for (m,ci) in db.rows do
    let n := ci.name
    if let some (orig, prev) := previous[n]? then
      let .thmInfo t := ci | throwError "Duplicate non-theorem {n}"
      let .thmInfo first := prev | throwError "Non-theorem at {n}"
      unless t.type == first.type && t.all == first.all && t.levelParams == first.levelParams do
        throwError "Incompatible duplicate {n}"
      unless first.value == t.value do throwError "Different proofs for {n}"
      logInfo m!"Duplicate {n} in {orig} and {m}. Same proof: {first.value == t.value}"
      same := same + 1
    previous := previous.insert n (m,ci)
    -- Some congruence theorems are automatically generated in more than
    -- one package. Replay coalesces declarations with the same name and
    -- statement. Check overlaps with the trusted base under a fresh name.
    if let some base := env.find? n then
      let .thmInfo t := ci | throwError "Unexpected non-theorem overlap {n}"
      unless base.type == t.type do throwError "Incompatible base entry {n}"
      let test := Name.num `BoundaryAudit.recheck fresh
      let thm := Declaration.thmDecl { t with name := test, all := [test] }
      match env.toKernelEnv.addDeclCore 0 0 thm none with
      | .ok _ =>
        logInfo m!"Kernel checked the base overlap {n} from {m} as {test}."
        fresh := fresh + 1
      | .error e => throwError "Kernel rejected {n}: {e.toMessageData {}}"
      ext := ext.insert n
    if ci matches .axiomInfo .. then throwError "Axiom {n} in {m}"
    if ci.isUnsafe || ci.isPartial then
      if ci.isTheorem || !n.toString.endsWith "._unsafe_rec" then
        throwError "Unexpected implementation {n}"
      skipped := skipped + 1
      continue
    if ci.isTheorem then
      thms := thms + 1
      if (`Gromov).isPrefixOf m then groups := groups + 1
    checked := checked + 1
    for a in ci.getUsedConstantsAsSet do
      if let some (_,dep) := db.entries[a]? then
        if dep.isUnsafe || dep.isPartial then
          throwError "Implementation dependency {a} of {n}"
      else
        unless env.contains a do throwError "Unresolved dependency {a} of {n}"
        ext := ext.insert a
  unless db.entries.contains `OneSided.manifoldTheorem &&
    db.entries.contains `FormalConjecturesCheck.gromov_forward && thms > 0 && groups > 0 do
    throwError "Missing classification or group theory"
  let mut used : NameSet := {}
  let mut count : Nat := 0
  for a in ext do
    count := count + 1
    for ax in ← collectAxioms a do
      unless [`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in base dependency {a}"
      used := used.insert ax
  unless count > 0 do throwError "No base dependencies"
  logInfo m!"Repeated names inside the graph: {same}. Base overlaps checked under fresh names: {fresh}."
  logInfo m!"Checked {checked} safe declarations including private helpers, {thms} theorem entries ({groups} from Gromov)."
  logInfo m!"Skipped {skipped} recursion implementations. No safe declaration references them."
  logInfo m!"Collected axioms of {count} distinct base dependencies. All axioms: {used.toList}"

end
end BoundaryAudit
