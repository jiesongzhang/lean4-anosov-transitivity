import OneSided.DirectMixing
import Lean

/- The fixed-time limit and "all sufficiently large n" are both
expanded here. No cyclic pieces, periodic data or measure hypothesis
appear in the statement. The leaf geometry remains an input. -/
open OneSided Filter
open scoped Topology

example {M E : Type} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : M ≃ₜ M} (C : Cocycle (⇑f) E) {N : ℕ} (hN : 0 < N)
    (leaves : LeafGeometry (power f N) (Module.finrank ℝ E) (fun j => C.envelope (N*j)))
    (h : Tendsto (fun n : ℕ =>
      Real.log (⨆ x, ‖(segment f C.step n x).toContinuousLinearMap‖ *
        ‖(segment f C.step n x).symm.toContinuousLinearMap‖) / (n : ℝ)) atTop (𝓝 0)) :
    ∀ U V : Set M, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
      ∃ k : ℕ, ∀ n ≥ k, ∃ x ∈ U, f^[n] x ∈ V :=
  fun U V hu u hv v => eventually_atTop.mp (mixing_of_zero_rate C hN leaves h U V hu u hv v)

#check OrbitBrackets.mixing_of_transitive
#check mixing_of_zero_rate
#check mixing_of_intrinsic_zero_rate
#print axioms OrbitBrackets.mixing_of_transitive
#print axioms mixing_of_zero_rate
#print axioms mixing_of_intrinsic_zero_rate

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let excluded := [`PaperLib, `TauCeti, `OneSided.GeometricCore, `OneSided.Subexponential,
    `OneSided.PaperLib, `OneSided.Periodic, `OneSided.Cocycle, `OneSided.Detection, `OneSided.Scope]
  for mod in env.header.moduleNames do
    if excluded.any (·.isPrefixOf mod) then
      throwError "Unexpected direct mixing import {mod}"
  logInfo "Direct mixing import check passed."
