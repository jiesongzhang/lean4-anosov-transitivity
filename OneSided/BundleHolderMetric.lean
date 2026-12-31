module

public import OneSided.BundleHolderBounds

/-!
# Local representation of the tangent metric

Differentiability of the metric section gives a locally Hölder family
of real bilinear forms in tangent coordinates. The model norm itself
does not have to arise from an inner product.
-/

@[expose] public section
open Manifold Bundle Filter Topology ContinuousLinearMap
namespace OneSided.BundleHolder

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] (I : ModelWithCorners ℝ W H)
    [MetricSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    [h : IsContMDiffRiemannianBundle I 1 W (fun x : M => TangentSpace I x)]

set_option backward.isDefEq.respectTransparency false in
theorem metric_holder (p : M) :
    ∃ m : M → W →L[ℝ] W →L[ℝ] ℝ, LocalHolder m p ∧
      ∀ᶠ y in 𝓝 p, ∀ u v, m y u v = inner ℝ (write I p y u) (write I p y v) := by
  obtain ⟨g,hg,he⟩ := h.exists_contMDiff
  let m : M → W →L[ℝ] W →L[ℝ] ℝ := fun y =>
    inCoordinates W (TangentSpace I) (W →L[ℝ] ℝ) (fun x => TangentSpace I x →L[ℝ] ℝ)
      p y p y (g y)
  have hm : ContMDiffAt I 𝓘(ℝ,W →L[ℝ] W →L[ℝ] ℝ) 1 m p := by
    have h₀ := hg p
    rw [contMDiffAt_hom_bundle] at h₀
    exact h₀.2
  obtain ⟨C,hC,hc⟩ := vector_lip hm
  refine ⟨m,LocalHolder.of_lip hC hc,?_⟩
  filter_upwards [domain_nhds I p] with y hy u v
  unfold m
  rw [inCoordinates_apply_eq₂ hy hy (Set.mem_univ _),he]
  simp [write,(trivializationAt W (TangentSpace I) p).symmL_apply hy]

end OneSided.BundleHolder

