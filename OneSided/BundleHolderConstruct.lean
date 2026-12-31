module

public import OneSided.BundleHolderExtend
public import OneSided.BundleHolderColumns

/-!
# Construction of a full frame in tangent coordinates

The two normalized families of columns give an invertible matrix at
the center by complementarity. Invertibility persists on a neighborhood,
so the matrix identifies both entire summands there. In particular, no
rank assumption is needed on either family.
-/

@[expose] public section
noncomputable section
open Manifold Bundle Filter Topology Function
namespace OneSided.BundleHolder

variable {W H M E V : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] [CompactSpace M]
    [IsContMDiffRiemannianBundle I 1 W (fun x : M => TangentSpace I x)]
    {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {p : M}

set_option backward.isDefEq.respectTransparency false in
theorem frame (H₁ : AnosovSplitting I f S U)
    (hf : ContMDiff I I 2 f) (hi : ContMDiff I I 2 f.symm)
    (s : E ≃ₗᵢ[ℝ] S p) (u : V ≃ₗᵢ[ℝ] U p) :
    ∃ Q : M → ((E × V) ≃L[ℝ] W), LocalHolder (fun y => (Q y : (E × V) →L[ℝ] W)) p ∧
      ∀ᶠ y in 𝓝 p, FrameAt (S y) (U y) ((write I p y).comp (Q y : (E × V) →L[ℝ] W)) := by
  have H₂ := H₁.reverse (hf.mdifferentiable (by norm_num)) (hi.mdifferentiable (by norm_num))
  obtain ⟨A,hA,hA₀,ha⟩ := columns H₁ hf hi s
  obtain ⟨B,hB,hB₀,hb⟩ := columns H₂ hi hf u
  let F (y : M) := (A y).comp (ContinuousLinearMap.fst ℝ E V) +
    (B y).comp (ContinuousLinearMap.snd ℝ E V)
  have hF : LocalHolder F p :=
    (hA.clm_comp (LocalHolder.const _)).add (hB.clm_comp (LocalHolder.const _))
  have he (y : M) (z : E × V) : F y z = A y z.1 + B y z.2 := rfl
  have hi₀ : Injective (write I p p) :=
    (show LeftInverse (read I p p) (write I p p) from read_write (mem_domain I p)).injective
  have h₀ : Bijective (F p) := by
    apply bijective_center (H₁.split p) s u (F p) (write I p p) hi₀
    intro z
    rw [he,map_add,hA₀,hB₀]
  obtain ⟨Q,hQ,hq⟩ := hF.lift_equiv h₀
  refine ⟨Q,hQ,?_⟩
  filter_upwards [ha,hb,hq,domain_nhds I p] with y hy hz hq' hpy
  have hsurj : Surjective (write I p y) :=
    (show RightInverse (read I p y) (write I p y) from write_read hpy).surjective
  refine frame_of_axes (H₁.split y) (hsurj.comp (Q y).surjective) ?_ ?_
  · intro v
    rw [hq',ContinuousLinearMap.comp_apply,he]
    simp only [map_zero,add_zero]
    exact hy v
  · intro v
    rw [hq',ContinuousLinearMap.comp_apply,he]
    simp only [map_zero,zero_add]
    exact hz v

end OneSided.BundleHolder

