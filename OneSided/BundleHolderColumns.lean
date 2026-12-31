module

public import OneSided.BundleHolderNormalize
public import OneSided.BundleHolderMetric
public import OneSided.BundleHolderProjector

/-!
# Local orthonormal columns in one invariant summand

A fixed basis at the chart center is transported in coordinates and
projected into the varying subspace. The Riemannian metric then
normalizes the columns without changing their Hölder regularity.
-/

@[expose] public section
noncomputable section
open Manifold Bundle Filter Topology
namespace OneSided.BundleHolder

variable {W H M E : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] [CompactSpace M]
    [IsContMDiffRiemannianBundle I 1 W (fun x : M => TangentSpace I x)]
    {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {p : M}

set_option backward.isDefEq.respectTransparency false in
theorem columns (H₁ : AnosovSplitting I f S U)
    (hf : ContMDiff I I 2 f) (hi : ContMDiff I I 2 f.symm) (e : E ≃ₗᵢ[ℝ] S p) :
    ∃ Q : M → E →L[ℝ] W, LocalHolder Q p ∧
      (∀ u, write I p p (Q p u) = (e u).val) ∧
      ∀ᶠ y in 𝓝 p, ∀ u, write I p y (Q y u) ∈ S y ∧ ‖write I p y (Q y u)‖ = ‖u‖ := by
  let J := (read I p p).comp ((S p).subtypeL.comp e.toContinuousLinearEquiv.toContinuousLinearMap)
  let F (y : M) := (projector H₁.split p y).comp J
  have hF : LocalHolder F p := (projector_holder H₁ hf hi p).clm_comp (LocalHolder.const J)
  have he (y : M) (hy : y ∈ domain I p) (u : E) :
      write I p y (F y u) = proj (H₁.split y) (write I p y (J u)) :=
    write_read hy _
  have hx (u : E) : write I p p (F p u) = (e u).val := by
    rw [he p (mem_domain I p)]
    change proj (H₁.split p) (write I p p (read I p p (e u).val)) = _
    rw [write_read (mem_domain I p),proj_self _ (e u).property]
  obtain ⟨m,hm,hm'⟩ := metric_holder I p
  have hs : ∀ᶠ y in 𝓝 p, ∀ u v, m y u v = m y v u := by
    filter_upwards [hm'] with y hy u v
    rw [hy,hy,real_inner_comm]
  have his (u v : E) : m p (F p u) (F p v) = inner ℝ u v := by
    rw [hm'.self_of_nhds,hx,hx]
    exact e.inner_map_map u v
  obtain ⟨B,hB,hb,hb'⟩ := normalize hm hF hs his
  refine ⟨fun y => (F y).comp (B y),hF.clm_comp hb,?_,?_⟩
  · intro u
    rw [ContinuousLinearMap.comp_apply,hB]
    exact hx u
  filter_upwards [domain_nhds I p,hm',hb'] with y hy hym hyb u
  rw [ContinuousLinearMap.comp_apply]
  constructor
  · rw [he _ hy]
    exact proj_mem _ _
  · have h := hyb u u
    rw [hym,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

end OneSided.BundleHolder

