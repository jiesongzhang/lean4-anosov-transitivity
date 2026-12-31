module

public import OneSided.AtlasTests
public import OneSided.HolonomyDerivative
public import OneSided.LocalCriterion

/-!
# From normalized chords to all the rescaled disk tests

The two endpoint products have lengths j and j-k. At the common
pullback time the derivative is the holonomy of the linear cocycle.
Its two uniform bounds are absorbed by the same cost as the chart
analysis.
-/

@[expose] public section

open Function Filter Metric Set Topology MeasureTheory Module
open scoped OneSided.OrbitLeaf
namespace OneSided.TangentAtlas

variable {M E : Type} [MetricSpace M] [CompactSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {f : M ≃ₜ M} {N : ℕ}
    {A : PathAtlas (power f N)} {U : PathAtlas (power f N).symm}
    {C : Cocycle (⇑f) E} {D : LeafDifferential A C} (K : TangentAtlas D)
    {H : C.StepCharts} (V : H.Chords A)
    (hv : ∀ x z, V.v x z = D.coord x z - D.coord x x)
    (hr : V.Recenter) (hc : H.DiagonalControl) (h11 : C.Equation11)
    {δ : ℝ} (ht : H.HolonomyScale N U δ)

include K V hv hr hc h11 ht in
theorem smoothTests (S : DiskScales C A U) (hρ : S.ρ = K.ρ) (hC : S.cost = K.cost)
    (R : DiskExtension A U S.ε δ) : S.SmoothTests := by
  intro a
  obtain ⟨G,hG,he,hs⟩ := a.extend R
  apply K.realization a hρ hC G hG he (fun z hz => (hs z hz).1.continuousWithinAt)
  intro z hz
  obtain ⟨T,hd,hb⟩ := V.transport_derivative D hv hr hc h11 ht (hs z hz).1 (hs z hz).2
    (K.tangent _ z) (K.tangent _ (G z))
  refine ⟨T,hd,?_⟩
  rw [he hz,a.out_pt] at hb
  exact hb

end OneSided.TangentAtlas
