import OneSided.Subexponential
import Lean

/- This test compiles on the direct imports alone. It expands both (1.1)
and mixing, so the statement exposes the two quantifier orders. -/
open OneSided Filter
open scoped Topology

example {M E : Type} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : M ≃ₜ M} (C : Cocycle (⇑f) E) (geometry : GeometricInputs C)
    (h : Tendsto (fun n : ℕ =>
      Real.log (⨆ x, ‖(segment f C.step n x).toContinuousLinearMap‖ *
        ‖(segment f C.step n x).symm.toContinuousLinearMap‖) / (n : ℝ)) atTop (𝓝 0)) :
    ∀ U V : Set M, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
      ∃ N : ℕ, ∀ n ≥ N, ∃ x ∈ U, f^[n] x ∈ V :=
  open_sets_of_eq11 C geometry h

#check OneSided.transitive_of_eq11
#check OneSided.mixing_of_eq11
#print axioms OneSided.mixing_of_eq11
#print axioms OneSided.transitive_of_eq11
#print axioms OneSided.no_repeller_of_eq11
#print axioms OneSided.Cocycle.equation11_iff
#print axioms OneSided.Cocycle.equation11_iff_good_lengths

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let excluded := [`PaperLib, `TauCeti, `OneSided.PaperLib, `OneSided.Periodic,
    `OneSided.Cocycle, `OneSided.LeastPeriod, `OneSided.Gelfand, `OneSided.Detection,
    `OneSided.Cone, `OneSided.Closing, `OneSided.RegularReturns,
    `OneSided.Splitting, `OneSided.FromSplitting]
  for mod in env.header.moduleNames do
    if excluded.any (·.isPrefixOf mod) then
      throwError "The standalone proof of (1.1) ⇒ mixing imported {mod}"
  logInfo "Direct import check passed. No project periodic route, PaperLib or TauCeti."
