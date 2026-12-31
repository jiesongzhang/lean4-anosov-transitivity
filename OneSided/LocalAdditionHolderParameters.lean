module

public import OneSided.LocalAdditionParameters
public import OneSided.BundleHolderLocal

/-!
# Hölder estimates with continuously varying parameter

Only the spatial derivatives are compared, always at the same
parameter. Thus the family of frames need only be continuous. The
ambient estimate on the derivative controls pairs of spatial points
throughout a common neighborhood.
-/

@[expose] public section
noncomputable section
open Function Filter Set Topology
open scoped ContDiff
namespace OneSided.LocalAddition

variable {P D Z B : Type} [TopologicalSpace P]
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : P → Z → B} {d : P → D} {F : D × Z → B} {p : P}

theorem spatial_formula (dc : ContinuousAt d p) (hF : ContDiffAt ℝ 1 F (d p,0))
    (h : ∀ᶠ t : P × Z in 𝓝 (p,0), f t.1 t.2 = F (d t.1,t.2)) :
    ∀ᶠ t : P × Z in 𝓝 (p,0),
      fderiv ℝ (f t.1) t.2 = Parametric.spatial F (d t.1,t.2) := by
  have ht : Tendsto (fun t : P × Z => (d t.1,t.2)) (𝓝 (p,0)) (𝓝 (d p,0)) :=
    dc.tendsto.prodMap_nhds tendsto_id
  filter_upwards [ht.eventually (hF.eventually (by norm_num)),
    eventually_eventually_nhds.mpr h] with t hc he
  have hd := (hc.differentiableAt one_ne_zero).hasFDerivAt.comp t.2
    (hasFDerivAt_prodMk_right (d t.1) t.2)
  have hv : f t.1 =ᶠ[𝓝 t.2] F ∘ Prod.mk (d t.1) :=
    ((continuous_const (y := t.1)).prodMk continuous_id).continuousAt.eventually he
  exact (hd.congr_of_eventuallyEq hv).fderiv

theorem spatial_holder_pair (dc : ContinuousAt d p) (hF : ContDiffAt ℝ 1 F (d p,0))
    (hD : BundleHolder.LocalHolder (fderiv ℝ F) (d p,0))
    (h : ∀ᶠ t : P × Z in 𝓝 (p,0), f t.1 t.2 = F (d t.1,t.2)) :
    ∃ K α : ℝ, 0 ≤ K ∧ 0 < α ∧ α ≤ 1 ∧ ∀ᶠ t : P × Z × Z in 𝓝 (p,0,0),
      ‖fderiv ℝ (f t.1) t.2.2 - fderiv ℝ (f t.1) t.2.1‖ ≤ K * dist t.2.1 t.2.2 ^ α := by
  have hS : BundleHolder.LocalHolder (Parametric.spatial F) (d p,0) :=
    hD.clm_comp (BundleHolder.LocalHolder.const (ContinuousLinearMap.inr ℝ D Z))
  obtain ⟨K,α,hK,hα,ha,hS⟩ := hS
  have h₁ : Tendsto (fun t : P × Z × Z => (t.1,t.2.1)) (𝓝 (p,0,0)) (𝓝 (p,0)) :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).tendsto _
  have h₂ : Tendsto (fun t : P × Z × Z => (t.1,t.2.2)) (𝓝 (p,0,0)) (𝓝 (p,0)) :=
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).tendsto _
  have ht : Tendsto (fun t : P × Z => (d t.1,t.2)) (𝓝 (p,0)) (𝓝 (d p,0)) :=
    dc.tendsto.prodMap_nhds tendsto_id
  have he := spatial_formula dc hF h
  refine ⟨K,α,hK,hα,ha,?_⟩
  filter_upwards [h₁.eventually he,h₂.eventually he,
    ((ht.comp h₁).prodMk_nhds (ht.comp h₂)).eventually hS] with t he₁ he₂ hb
  change dist (Parametric.spatial F (d t.1,t.2.2)) (Parametric.spatial F (d t.1,t.2.1)) ≤
    K * dist (d t.1,t.2.1) (d t.1,t.2.2) ^ α at hb
  rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,dist_eq_norm] at hb
  rw [show fderiv ℝ (f t.1) t.2.2 = _ from he₂,show fderiv ℝ (f t.1) t.2.1 = _ from he₁]
  exact hb

theorem spatial_holder (dc : ContinuousAt d p) (hF : ContDiffAt ℝ 1 F (d p,0))
    (hD : BundleHolder.LocalHolder (fderiv ℝ F) (d p,0))
    (h : ∀ᶠ t : P × Z in 𝓝 (p,0), f t.1 t.2 = F (d t.1,t.2)) :
    ∃ K α : ℝ, 0 ≤ K ∧ 0 < α ∧ ∀ᶠ t : P × Z in 𝓝 (p,0),
      ‖fderiv ℝ (f t.1) t.2 - fderiv ℝ (f t.1) 0‖ ≤ K * ‖t.2‖ ^ α := by
  obtain ⟨K,α,hK,hα,_,hs⟩ := spatial_holder_pair dc hF hD h
  have ht : Tendsto (fun t : P × Z => (t.1,(0 : Z),t.2)) (𝓝 (p,0)) (𝓝 (p,0,0)) :=
    (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).tendsto _
  refine ⟨K,α,hK,hα,?_⟩
  filter_upwards [ht.eventually hs] with t hb
  simpa only [dist_zero_left] using! hb

end OneSided.LocalAddition
