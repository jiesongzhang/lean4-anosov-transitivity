import Lean.Replay
import Lean.Util.Path

/-!
A batched version of Lean 4.36's leanchecker. The baseline contains Mathlib
and its dependencies only. Read the *last* olean part, which includes private
proof bodies. Replay the dependency graph in topological order using
Kernel.Environment.replay, including the vendored and Git dependencies.
Each module starts in the kernel environment obtained by replaying its
predecessors. No target is imported into this environment as trusted code.

The kernel API omits unsafe and partial constants, in particular elaborator
implementations. Record their count explicitly. Audit.lean independently
checks the axioms used by the mathematical declarations.
-/

open Lean

namespace ReplayClosure

structure Context where
  env : Kernel.Environment
  seen : NameSet
  modules : Nat := 0
  entries : Nat := 0
  skipped : Nat := 0
  proofs : Nat := 0

partial def visit (r : IO.Ref Context) (m : Name) : IO Unit := do
  if (← r.get).seen.contains m then return
  let f ← findOLean m
  let mut files := #[f]
  for level in [OLeanLevel.server, OLeanLevel.private] do
    let part := level.adjustFileName f
    if ← part.pathExists then files := files.push part
  let parts ← readModuleDataParts files
  if h : parts.size = 0 then throw <| IO.userError s!"no data for {m}" else
  if parts[0].1.isModule && parts.size != 3 then
    throw <| IO.userError s!"missing private or server olean for {m}"
  let data := parts[parts.size - 1].1
  for i in parts[0].1.imports do visit r i.module
  let s ← r.get
  let mut cs : Std.HashMap Name ConstantInfo := {}
  let mut skip := 0
  let mut proofs := 0
  if data.constNames.size != data.constants.size then
    throw <| IO.userError s!"mismatched constant table in {m}"
  for n in data.constNames, ci in data.constants do
    if ci.isTheorem then proofs := proofs + 1
    if ci.isUnsafe || ci.isPartial then
      if ci.isTheorem then throw <| IO.userError s!"unsafe theorem {n} in {m}"
      IO.println s!"Omitted implementation in {m}: {n}"
      skip := skip + 1
    if ci matches .axiomInfo .. then
      throw <| IO.userError s!"unexpected axiom declaration {n} in {m}"
    if ci.isTheorem && ci.getUsedConstantsAsSet.contains `sorryAx then
      throw <| IO.userError s!"placeholder proof {n} in {m}"
    cs := cs.insert n ci
  let checked ← s.env.replay cs
  r.set {
    env := checked
    seen := s.seen.insert m
    modules := s.modules + 1
    entries := s.entries + cs.size
    skipped := s.skipped + skip
    proofs := s.proofs + proofs }
  IO.println s!"Checked {m} ({cs.size} entries, {skip} unsafe/partial)"
  (← IO.getStdout).flush

end ReplayClosure

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Mathlib}] {} 0 (loadExts := false) (level := .exported) (leakEnv := true)
  let seen := base.header.moduleNames.foldl (fun a m ↦ a.insert m) (∅ : NameSet)
  let r ← IO.mkRef { env := base.toKernelEnv, seen := seen : ReplayClosure.Context }
  let targets := if args.isEmpty then ["OneSided"] else args
  for target in targets do ReplayClosure.visit r target.toName
  let s ← r.get
  if s.modules == 0 then throw <| IO.userError "empty replay"
  IO.println s!"Theorem entries: {s.proofs}. No theorem omitted."
  IO.println s!"Kernel replay complete: {s.modules} modules, {s.entries} entries, {s.skipped} unsafe/partial omitted by Lean."
