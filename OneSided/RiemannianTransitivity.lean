module

public import OneSided.LocalCoordinates
public import OneSided.RiemannianRate
public import OneSided.RiemannianHorizontal
public import OneSided.RotatedCriterion

/-!
# Transitivity from equation (1.1) on a Riemannian manifold

The stable space here is defined solely by decay of tangent vectors.
The chart hypotheses are local. Neither a leaf measure nor regularity
of holonomy is supplied as input to these results.
-/

@[expose] public section
open Manifold Filter Topology Function Bundle Set Module

namespace OneSided.BlockCharts

variable {W H M E V : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [CompactSpace M] [ConnectedSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsManifold I 1 M] [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {f : M ≃ₜ M} (B : BlockCharts f E V)
    {J : M → M → E ≃ₗᵢ[ℝ] E} (G : B.HolderChords J)
    (hc : B.LocalCoordinates I) (hm : B.HorizontalNorm I)
    (hf : ContMDiff I I 1 f) (hi : ContMDiff I I 1 f.symm)

include G hc hm hf

/-- The supremum uses the restriction of the actual tangent map to
the stable spaces with the given Riemannian norm. -/
theorem transitive_of_riemannian
    (h : stableSpace.Equation11 (hf.mdifferentiable one_ne_zero)
      (hi.mdifferentiable one_ne_zero)) : Transitive f := by
  have m := B.horizontal_of_tangent I (fun x => (hc.center x).contMDiffAt) hm
  exact B.transitive_of_local_charts G m (hc.strict hf)
    ((G.rate_iff m hc.dimension _ _ (fun x => (hc.center x).mdifferentiableAt one_ne_zero)).mp h)

omit [FiniteDimensional ℝ W]

/-- A forward-only formulation using length comparisons on decaying
vectors. Even differentiability of the inverse is unnecessary here. -/
theorem transitive_of_stretch (h : StableRate I f) : Transitive f := by
  have m := B.horizontal_of_tangent I (fun x => (hc.center x).contMDiffAt) hm
  rcases subsingleton_or_nontrivial M with hM | hM
  · apply transitive_iff.mpr
    rintro U V _ ⟨x,hx⟩ _ ⟨y,hy⟩
    exact ⟨0,x,hx,by rwa [Subsingleton.elim (f^[0] x) y]⟩
  let := B.nontrivial_horizontal G m
  exact B.transitive_of_local_charts G m (hc.strict hf)
    (G.zeroRate_of_stable m (hf.mdifferentiable one_ne_zero)
      (fun x => (hc.center x).mdifferentiableAt one_ne_zero) hm h)

/-- In stable dimension one there is no distortion hypothesis. -/
theorem transitive_of_stable_line (hd : finrank ℝ E = 1) : Transitive f := by
  have m := B.horizontal_of_tangent I (fun x => (hc.center x).contMDiffAt) hm
  let D := G.settings m
  exact B.transitive_of_local_charts G m (hc.strict hf)
    ((B.equation11_iff J D.regular).mp (D.derivative.equation11_of_finrank_one hd))

end OneSided.BlockCharts
