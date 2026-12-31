module

public import OneSided.BundleHolderRecurrence
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Two-point local Hölder estimates

Neither an exponent nor a bound is fixed in advance. Smooth changes of
the target preserve such an estimate. Products use the smaller exponent.
-/

@[expose] public section
open Filter Function Set Topology
namespace OneSided.BundleHolder

variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

def LocalHolder (f : X → Y) (x : X) : Prop :=
  ∃ C α : ℝ, 0 ≤ C ∧ 0 < α ∧ α ≤ 1 ∧
    ∀ᶠ t : X × X in 𝓝 (x,x), dist (f t.2) (f t.1) ≤ C * dist t.1 t.2 ^ α

namespace LocalHolder
variable {x : X} {f g : X → Y}

theorem of_lip {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ t : X × X in 𝓝 (x,x), dist (f t.1) (f t.2) ≤ C * dist t.1 t.2) :
    LocalHolder f x := by
  refine ⟨C,1,hC,zero_lt_one,le_rfl,?_⟩
  filter_upwards [h] with t ht
  rwa [Real.rpow_one,dist_comm (f _)]

theorem const (y : Y) : LocalHolder (fun _ : X => y) x :=
  of_lip (le_refl 0) (by simp)

theorem continuousAt (h : LocalHolder f x) : ContinuousAt f x := by
  obtain ⟨C,α,hC,hα,_,h⟩ := h
  have ht : Tendsto (fun y => (x,y)) (𝓝 x) (𝓝 (x,x)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hl : Tendsto (fun y => C * dist x y ^ α) (𝓝 x) (𝓝 (C * dist x x ^ α)) :=
    (continuousAt_const.mul
      ((continuousAt_const.dist continuousAt_id).rpow_const (Or.inr hα.le))).tendsto
  rw [dist_self,Real.zero_rpow hα.ne',mul_zero] at hl
  exact tendsto_iff_dist_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
      (Eventually.of_forall fun _ => dist_nonneg) (ht.eventually h))

theorem eventually (h : LocalHolder f x) : ∀ᶠ y in 𝓝 x, LocalHolder f y := by
  obtain ⟨C,α,hC,hα,ha,h⟩ := h
  have ht : Tendsto (fun y => (y,y)) (𝓝 x) (𝓝 (x,x)) := tendsto_id.prodMk_nhds tendsto_id
  exact (ht.eventually h.eventually_nhds).mono fun _ hy => ⟨C,α,hC,hα,ha,hy⟩

theorem congr (h : LocalHolder f x) (he : f =ᶠ[𝓝 x] g) : LocalHolder g x := by
  obtain ⟨C,α,hC,hα,ha,h⟩ := h
  refine ⟨C,α,hC,hα,ha,?_⟩
  filter_upwards [h,(continuous_fst.tendsto (x,x)).eventually he,
    (continuous_snd.tendsto (x,x)).eventually he] with t ht h₁ h₂
  rwa [← h₁,← h₂]

theorem pair {g : X → Z} (hf : LocalHolder f x) (hg : LocalHolder g x) :
    LocalHolder (fun y => (f y,g y)) x := by
  obtain ⟨C,α,hC,hα,ha,hf⟩ := hf
  obtain ⟨D,β,hD,hβ,hb,hg⟩ := hg
  refine ⟨max C D,min α β,hC.trans (le_max_left _ _),lt_min hα hβ,
    (min_le_left _ _).trans ha,?_⟩
  have ht : ∀ᶠ t : X × X in 𝓝 (x,x), dist t.1 t.2 ≤ 1 :=
    (continuous_fst.dist continuous_snd).continuousAt.eventually
      (eventually_le_nhds (by simp))
  filter_upwards [ht,hf,hg] with t hd hu hv
  rw [Prod.dist_eq]
  exact max_le
    (hu.trans (mul_le_mul (le_max_left _ _)
      (rpow_mono_small dist_nonneg hd (lt_min hα hβ) (min_le_left _ _))
      (by positivity) (by positivity)))
    (hv.trans (mul_le_mul (le_max_right _ _)
      (rpow_mono_small dist_nonneg hd (lt_min hα hβ) (min_le_right _ _))
      (by positivity) (by positivity)))

section Smooth
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem smooth {v : X → E} (hv : LocalHolder v x) (u : E → F)
    (hu : ContDiffAt ℝ 1 u (v x)) : LocalHolder (u ∘ v) x := by
  obtain ⟨K,s,hs,hk⟩ := hu.exists_lipschitzOnWith
  have hm : v ⁻¹' s ∈ 𝓝 x := hv.continuousAt hs
  obtain ⟨C,α,hC,hα,ha,h⟩ := hv
  refine ⟨K*C,α,by positivity,hα,ha,?_⟩
  filter_upwards [prod_mem_nhds hm hm,h] with t ht he
  rw [mul_assoc]
  exact (hk.dist_le_mul _ ht.2 _ ht.1).trans
    (mul_le_mul_of_nonneg_left he (by positivity))

theorem clm_comp {v : X → E →L[ℝ] F} {u : X → F →L[ℝ] G}
    (hu : LocalHolder u x) (hv : LocalHolder v x) :
    LocalHolder (fun y => (u y).comp (v y)) x := by
  exact (hu.pair hv).smooth (fun z => z.1.comp z.2)
    (contDiffAt_fst.clm_comp contDiffAt_snd)

theorem add {u v : X → E} (hu : LocalHolder u x) (hv : LocalHolder v x) :
    LocalHolder (fun y => u y + v y) x :=
  (hu.pair hv).smooth (fun z => z.1+z.2) (contDiffAt_fst.add contDiffAt_snd)

theorem sub {u v : X → E} (hu : LocalHolder u x) (hv : LocalHolder v x) :
    LocalHolder (fun y => u y - v y) x :=
  (hu.pair hv).smooth (fun z => z.1-z.2) (contDiffAt_fst.sub contDiffAt_snd)

end Smooth
end LocalHolder
end OneSided.BundleHolder
