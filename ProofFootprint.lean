import Lean.Replay
import Lean.Util.Path
import Lean.Util.FoldConsts

/-!
# Which modules actually contribute to the proofs?

Follow constant references in declaration *values* from the private olean
tables. This is a dependency report, separate from kernel rechecking.
References into Mathlib, Lean and other base packages are terminal. The
numbers include generated declarations and need not equal the size of a
minimal proof. A proof of a more general lemma can use fewer entries than
the specialization, or more entries than an alternate proof.
-/

open Lean

namespace ProofFootprint

def families : List Name :=
  [`OneSided, `SmoothDynamics, `PaperLib, `TauCeti, `OAI, `Gromov]

structure Db where
  seen : NameSet := {}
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
  for n in data.constNames, ci in data.constants do
    ref.modify fun db ↦ { db with entries := db.entries.insert n (m,ci) }

structure Reach where
  names : Std.HashSet Name := {}
  proofs : Nat := 0
  modules : Std.HashMap Name Nat := {}

partial def visit (db : Db) (ref : IO.Ref Reach) (n : Name) : IO Unit := do
  if (← ref.get).names.contains n then return
  if n == `sorryAx then throw <| IO.userError "placeholder dependency"
  let some (m,ci) := db.entries[n]? | return
  if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"unsafe proof dependency {n}"
  ref.modify fun s ↦ {
    names := s.names.insert n
    proofs := s.proofs + (if ci.isTheorem then 1 else 0)
    modules := s.modules.insert m (s.modules.getD m 0 + 1) }
  if let some v := ci.value? (allowOpaque := true) then
    for dep in v.getUsedConstants do visit db ref dep

def report (db : Db) (target : Name) (listMods : Bool) : IO Reach := do
  let ref ← IO.mkRef ({} : Reach)
  visit db ref target
  let hit ← ref.get
  unless hit.names.contains target do throw <| IO.userError s!"missing target {target}"
  IO.println s!"{target}: {hit.modules.size} modules, {hit.names.size} entries, {hit.proofs} theorem entries"
  let names := hit.modules.toList.toArray.qsort (fun x y ↦ x.1.toString < y.1.toString)
  for p in families do
    let sub := names.filter fun e ↦ p.isPrefixOf e.1
    let c := sub.foldl (fun i e ↦ i + e.2) 0
    IO.println s!"  {p}: {sub.size} modules, {c} entries"
  if listMods then
    for (m,count) in names do IO.println s!"    {m} {count}"
  (← IO.getStdout).flush
  return hit

end ProofFootprint

open ProofFootprint

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let ref ← IO.mkRef ({} : Db)
  load ref `OneSided
  let db ← ref.get
  IO.println s!"Imported project and external module tables: {db.seen.toList.length}"
  let target ← report db `OneSided.manifoldTheorem true
  let paper ← report db `OneSided.AnosovSplitting.theoremA false
  let growth ← report db `OneSided.growthTheorem false
  let dyn ← report db `OneSided.AnosovSplitting.stable_dynamics false
  let chart ← report db `OneSided.AnosovSplitting.local_regularity_lemma false
  for name in [`OneSided.AnosovSplitting.theoremA,
      `OneSided.AnosovSplitting.backwardNorm, `OneSided.AnosovSplitting.model_root_count] do
    unless target.names.contains name do throw <| IO.userError s!"missing manifold dependency {name}"
  for name in [`OneSided.growthTheorem, `GeneratesNS.main_gromov_theorem,
      `OneSided.discreteRepresentation, `OneSided.AnosovSplitting.localCharts] do
    unless paper.names.contains name && target.names.contains name do
      throw <| IO.userError s!"missing classification dependency {name}"
  for name in [`FormalConjecturesCheck.gromov_forward, `GeneratesNS.main_gromov_theorem,
      `GeneratesNS.theorem_3_1, `GeneratesNS.exists_nontrivial_harmonic] do
    unless growth.names.contains name do throw <| IO.userError s!"missing Gromov dependency {name}"
  for hit in [dyn,chart] do
    if hit.modules.toList.any (fun e ↦ (`Gromov).isPrefixOf e.1) then
      throw <| IO.userError "Gromov entered a pre-classification proof"
  IO.println "Classification uses the Gromov proof. Stable dynamics and local regularity do not."
