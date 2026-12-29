import OneSided.BlockPowers
import OneSided.CrossExpansive
import Lean

/- The input to the product assertion is purely local. The final example
has an additional measured hypothesis and uses the original time scale. -/
open OneSided Filter Set
open scoped Topology

variable {M S U : Type} [MetricSpace M] [CompactSpace M] {g : M ≃ₜ M}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  (B : BlockCharts g S U) (hf : LocallyLipschitz g) (hi : LocallyLipschitz g.symm)

example : Dynamics.IsTopologicalAnosov g := B.topologicalAnosov

example : ∀ᶠ N : ℕ in atTop, Nonempty (AtlasPair (power g N)) :=
  B.power_pairs hf hi

example : ∃ (N : ℕ) (_ : 0 < N) (W : Plaques (power g N)),
    (∀ x, range (W.incl x) = Dynamics.stableSet g x) ∧ LocalProduct g W.S W.o W.incl :=
  B.original_product hf hi

example (x : M) (n : ℕ) :
    (∀ᶠ z in 𝓝 (0 : S × U), g^[n] (B.φ x z) = B.φ (g^[n] x) (B.travelMap x n z)) ∧
    ∀ v : S, fderiv ℝ (B.travelMap x n) 0 (v,0) = (segment g B.stable n x v,0) := by
  obtain ⟨L,hd,hv⟩ := B.travel_derivative x n
  exact ⟨B.travel_germ x n,by rw [hd.fderiv]; exact hv⟩

example [ConnectedSpace M] [Nontrivial M] [MeasurableSpace M] [BorelSpace M] [Nontrivial S]
    (J : M → M → S ≃ₗᵢ[ℝ] S)
    (hJ : FiberCocycle.ContinuousInFrames (g := ⇑g) (V := fun _ => S) B.stable J)
    (I : (B.adapted hf hi).pair.Slides (B.cocycle J hJ))
    (h : Tendsto (fun n : ℕ => Real.log (⨆ x,
      ‖B.horizontal n x‖ * ‖(B.stableDerivative n x).symm.toContinuousLinearMap‖) / (n : ℝ))
        atTop (𝓝 0)) :
    ∀ V W : Set M, IsOpen V → V.Nonempty → IsOpen W → W.Nonempty →
      ∃ n : ℕ, ∃ x ∈ V, g^[n] x ∈ W :=
  transitive_iff.mp (B.transitive_of_adapted hf hi J hJ I h)

#print axioms BlockCharts.topologicalAnosov
#print axioms BlockCharts.original_product
#print axioms BlockCharts.transitive_of_adapted

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let excluded := [`OneSided.Spectral, `OneSided.DirectMixing, `OneSided.BlockMixing,
    `OneSided.Closing, `OneSided.CrossClosing, `OneSided.Detection, `OneSided.FromSplitting,
    `OneSided.Scope, `OneSided.ConservativeMixing, `PaperLib.Probability, `TauCeti]
  for mod in env.header.moduleNames do
    if excluded.any (·.isPrefixOf mod) then
      throwError "Unexpected block transitivity import {mod}"
  logInfo "Block transitivity uses no mixing, cyclic closing, scope converse or periodic route."
