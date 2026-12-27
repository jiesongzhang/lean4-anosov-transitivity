import OneSided.Direct
import Lean

/- Test the exact fixed-time supremum and the open-set conclusion
in a fresh environment without spectral decomposition or mixing. -/
open OneSided Filter
open scoped Topology

example {M E : Type} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : M ≃ₜ M} (C : Cocycle (⇑f) E) {N : ℕ}
    (leaves : LeafGeometry (power f N) (Module.finrank ℝ E) (fun j => C.envelope (N*j)))
    (h : Tendsto (fun n : ℕ =>
      Real.log (⨆ x, ‖(segment f C.step n x).toContinuousLinearMap‖ *
        ‖(segment f C.step n x).symm.toContinuousLinearMap‖) / (n : ℝ)) atTop (𝓝 0)) :
    ∀ U V : Set M, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
      ∃ n : ℕ, ∃ x ∈ U, f^[n] x ∈ V :=
  hit_of_zero_rate C leaves h

#check OneSided.transitive_of_zero_rate
#check OneSided.transitive_of_pointwise_zero
#check OneSided.transitive_of_zero_step
#check OneSided.transitive_of_intrinsic_zero_rate
#print axioms OneSided.OrbitBrackets.transitive_or_repeller
#print axioms OneSided.transitive_of_zero_rate
#print axioms OneSided.transitive_of_pointwise_zero
#print axioms OneSided.transitive_of_zero_step
#print axioms OneSided.transitive_of_intrinsic_zero_rate

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let excluded := [`OneSided.Spectral, `OneSided.GeometricCore, `OneSided.Subexponential,
    `PaperLib, `TauCeti, `OneSided.PaperLib, `OneSided.Periodic,
    `OneSided.Cocycle, `OneSided.LeastPeriod, `OneSided.Gelfand, `OneSided.Detection,
    `OneSided.Cone, `OneSided.Closing, `OneSided.RegularReturns,
    `OneSided.Splitting, `OneSided.FromSplitting]
  for mod in env.header.moduleNames do
    if excluded.any (·.isPrefixOf mod) then
      throwError "The standalone proof of (1.1) ⇒ transitivity imported {mod}"
  for decl in [`OneSided.Spectral, `OneSided.Mixing, `OneSided.GeometricInputs] do
    if env.contains decl then throwError "Unexpected declaration {decl}"
  logInfo "Transitivity import check passed. No Spectral, Mixing, periodic route, PaperLib or TauCeti."
