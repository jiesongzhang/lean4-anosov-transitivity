module

public import OneSided.BundleHolderAlphaChart

/-!
# Chain and product rules for locally Hölder derivatives
-/

@[expose] public section
open Function Filter Topology
namespace OneSided
open BundleHolder

variable {X Y Z : Type} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem BundleHolder.LocalHolder.comp_lip {x : X} {g : Y → Z} {f : X → Y}
    (hg : LocalHolder g (f x)) (hf : ContinuousAt f x)
    {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ᶠ t : X × X in 𝓝 (x,x), dist (f t.1) (f t.2) ≤ K*dist t.1 t.2) :
    LocalHolder (g ∘ f) x := by
  obtain ⟨C,α,hC,hα,hα',hd⟩ := hg
  refine ⟨C*K^α,α,by positivity,hα,hα',?_⟩
  filter_upwards [(hf.tendsto.prodMap_nhds hf.tendsto).eventually hd,h] with t ht hu
  rw [mul_assoc,← Real.mul_rpow hK dist_nonneg]
  exact ht.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hu hα.le) hC)

theorem BundleHolder.LocalHolder.comp_c1 {x : E} {g : F → Z} {f : E → F}
    (hg : LocalHolder g (f x)) (hf : ContDiffAt ℝ 1 f x) : LocalHolder (g ∘ f) x := by
  obtain ⟨K,s,hs,hK⟩ := hf.exists_lipschitzOnWith
  apply hg.comp_lip hf.continuousAt K.coe_nonneg
  filter_upwards [prod_mem_nhds hs hs] with t ht
  exact hK.dist_le_mul _ ht.1 _ ht.2


namespace COneHolderAt
variable {x : E} {f : E → F} {g : F → G}

theorem comp (x : E) (hg : COneHolderAt g (f x)) (hf : COneHolderAt f x) :
    COneHolderAt (g ∘ f) x := by
  refine ⟨hg.c1.comp x hf.c1,?_⟩
  apply ((hg.deriv.comp_c1 hf.c1).clm_comp hf.deriv).congr
  filter_upwards [hf.c1.eventually (by norm_num),
    hf.c1.continuousAt.eventually (hg.c1.eventually (by norm_num))] with y h₁ h₂
  exact (fderiv_comp _ (h₂.differentiableAt one_ne_zero) (h₁.differentiableAt one_ne_zero)).symm

theorem prodMk {g : E → G} (hf : COneHolderAt f x) (hg : COneHolderAt g x) :
    COneHolderAt (fun y => (f y,g y)) x := by
  refine ⟨hf.c1.prodMk hg.c1,?_⟩
  have h₁ := (LocalHolder.const (ContinuousLinearMap.inl ℝ F G)).clm_comp hf.deriv
  have h₂ := (LocalHolder.const (ContinuousLinearMap.inr ℝ F G)).clm_comp hg.deriv
  apply (h₁.add h₂).congr
  filter_upwards [hf.c1.eventually (by norm_num),hg.c1.eventually (by norm_num)] with y hy hz
  have hd := ((hy.differentiableAt one_ne_zero).hasFDerivAt.prodMk
    (hz.differentiableAt one_ne_zero).hasFDerivAt).fderiv
  rw [hd]
  ext v <;> simp

theorem clm_apply {f : E → F →L[ℝ] G} {g : E → F}
    (hf : COneHolderAt f x) (hg : COneHolderAt g x) :
    COneHolderAt (fun y => f y (g y)) x :=
  (of_two (f := fun t : (F →L[ℝ] G) × F => t.1 t.2)
    (contDiffAt_fst.clm_apply contDiffAt_snd)).comp x (hf.prodMk hg)

end COneHolderAt
end OneSided

