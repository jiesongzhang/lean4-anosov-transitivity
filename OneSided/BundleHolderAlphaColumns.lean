module

public import OneSided.BundleHolderNormalize
public import OneSided.BundleHolderMetric
public import OneSided.BundleHolderProjector
public import OneSided.BundleHolderExtend

/-!
# Local orthonormal columns in one invariant summand

A fixed basis at the chart center is transported in coordinates and
projected into the varying subspace. The Riemannian metric then
normalizes the columns without changing their Hölder regularity.
-/

@[expose] public section
noncomputable section
open Manifold Bundle Filter Topology Function
namespace OneSided.BundleHolder

variable {W H M E : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    [IsContMDiffRiemannianBundle I 1 W (fun x : M => TangentSpace I x)]
    {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {p : M}

set_option backward.isDefEq.respectTransparency false in
theorem columns_of_projector (h : ∀ y, IsCompl (S y) (U y))
    (hp : LocalHolder (projector h p) p) (e : E ≃ₗᵢ[ℝ] S p) :
    ∃ Q : M → E →L[ℝ] W, LocalHolder Q p ∧
      (∀ u, write I p p (Q p u) = (e u).val) ∧
      ∀ᶠ y in 𝓝 p, ∀ u, write I p y (Q y u) ∈ S y ∧ ‖write I p y (Q y u)‖ = ‖u‖ := by
  let J := (read I p p).comp ((S p).subtypeL.comp e.toContinuousLinearEquiv.toContinuousLinearMap)
  let F (y : M) := (projector h p y).comp J
  have hF : LocalHolder F p := hp.clm_comp (LocalHolder.const J)
  have he (y : M) (hy : y ∈ domain I p) (u : E) :
      write I p y (F y u) = proj (h y) (write I p y (J u)) :=
    write_read hy _
  have hx (u : E) : write I p p (F p u) = (e u).val := by
    rw [he p (mem_domain I p)]
    change proj (h p) (write I p p (read I p p (e u).val)) = _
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


omit [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M]
  [IsContMDiffRiemannianBundle I 1 W (fun x : M => TangentSpace I x)] in
theorem complementary_holder (h : ∀ y, IsCompl (S y) (U y))
    (hp : LocalHolder (projector h p) p) :
    LocalHolder (projector (fun y => (h y).symm) p) p := by
  apply ((LocalHolder.const (ContinuousLinearMap.id ℝ W)).sub hp).congr
  filter_upwards [domain_nhds I p] with y hy
  ext v
  change v - read I p y (proj (h y) (write I p y v)) =
    read I p y (proj (h y).symm (write I p y v))
  rw [proj_sub (h y).symm,map_sub,read_write hy]

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

set_option backward.isDefEq.respectTransparency false in
theorem frame_of_projector (h : ∀ y, IsCompl (S y) (U y))
    (hp : LocalHolder (projector h p) p) (s : E ≃ₗᵢ[ℝ] S p) (u : V ≃ₗᵢ[ℝ] U p) :
    ∃ Q : M → ((E × V) ≃L[ℝ] W), LocalHolder (fun y => (Q y : (E × V) →L[ℝ] W)) p ∧
      ∀ᶠ y in 𝓝 p, FrameAt (S y) (U y) ((write I p y).comp (Q y : (E × V) →L[ℝ] W)) := by
  obtain ⟨A,hA,hA₀,ha⟩ := columns_of_projector h hp s
  obtain ⟨B,hB,hB₀,hb⟩ := columns_of_projector _ (complementary_holder h hp) u
  let F (y : M) := (A y).comp (ContinuousLinearMap.fst ℝ E V) +
    (B y).comp (ContinuousLinearMap.snd ℝ E V)
  have hF : LocalHolder F p :=
    (hA.clm_comp (LocalHolder.const _)).add (hB.clm_comp (LocalHolder.const _))
  have he (y : M) (z : E × V) : F y z = A y z.1 + B y z.2 := rfl
  have hi₀ : Injective (write I p p) :=
    (show LeftInverse (read I p p) (write I p p) from read_write (mem_domain I p)).injective
  have h₀ : Bijective (F p) := by
    apply bijective_center (h p) s u (F p) (write I p p) hi₀
    intro z
    rw [he,map_add,hA₀,hB₀]
  obtain ⟨Q,hQ,hq⟩ := hF.lift_equiv h₀
  refine ⟨Q,hQ,?_⟩
  filter_upwards [ha,hb,hq,domain_nhds I p] with y hy hz hq' hpy
  have hsurj : Surjective (write I p y) :=
    (show RightInverse (read I p y) (write I p y) from write_read hpy).surjective
  refine frame_of_axes (h y) (hsurj.comp (Q y).surjective) ?_ ?_
  · intro v
    rw [hq',ContinuousLinearMap.comp_apply,he]
    simp only [map_zero,add_zero]
    exact hy v
  · intro v
    rw [hq',ContinuousLinearMap.comp_apply,he]
    simp only [map_zero,zero_add]
    exact hz v

end OneSided.BundleHolder


