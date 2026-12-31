module

public import OneSided.BundleMetricRate
public import OneSided.BundleMetricSmooth

/-!
# Changing the metric in the C¹ setting

No compatibility between the original distance on the base and the
continuous Riemannian bundle is needed.
-/

@[expose] public section
open Manifold Bundle
open scoped ContDiff
namespace OneSided.AnosovSplitting
open BundleMetric

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [R : RiemannianBundle (fun x : M => TangentSpace I x)]
    [hR : IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [CompactSpace M] [Nonempty M]
    {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (A : AnosovSplitting I f S U)
    (hf : ContMDiff I I 1 f) (hi : ContMDiff I I 1 f.symm)

include A hf hi

theorem smooth_replacement_c1 (rate : stableSpace.Equation11 (hf.mdifferentiable one_ne_zero)
      (hi.mdifferentiable one_ne_zero)) :
    ∃ R' : BundleMetric.Metric I M, ContinuousMetric R' ∧ SmoothMetric I R' ∧
      splitting R' f S U ∧ BundleMetric.rate R' (hf.mdifferentiable one_ne_zero)
        (hi.mdifferentiable one_ne_zero) := by
  obtain ⟨R',hc,hs⟩ := smooth_auxiliary I R
  have hr : ContinuousMetric (I := I) (M := M) R := hR
  obtain ⟨K,hk⟩ := comparable hr hc
  refine ⟨R',hc,hs,hk.splitting_of A,?_⟩
  exact (equation11_iff hf hi hr hc).mp rate

end OneSided.AnosovSplitting


