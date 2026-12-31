module

public import OneSided.ChartVolume
public import OneSided.UnstableRegularApprox
public import OneSided.HolonomyChart

/-!
# From centered strict derivatives to ordinary C¹ regularity in fixed leaf charts
-/

@[expose] public section
noncomputable section
open Function Filter Set Topology
open scoped ContDiff
namespace OneSided.UnstableRegular

open Metric
variable {S T E : Type} [MetricSpace S] [MetricSpace T]
    [MeasurableSpace S] [MeasurableSpace T] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E]
    {c : S → OpenPartialHomeomorph E S} {d : T → OpenPartialHomeomorph E T}
    {ρ σ : ℝ} (C : LeafFrames c ρ) (D : LeafFrames d σ) {F : S → T}

include C D

lemma strict_in_charts {x : S} {y : T} {t : E}
    (ht : t ∈ (c x).source) (hy : F (c x t) ∈ (d y).target)
    (hc : ContinuousAt F (c x t))
    (h : ∃ A : E →L[ℝ] E, HasStrictFDerivAt
      ((d (F (c x t))).symm ∘ F ∘ c (c x t)) A 0) :
    ∃ A : E →L[ℝ] E, HasStrictFDerivAt ((d y).symm ∘ F ∘ c x) A t := by
  let u := c x t
  let v := F u
  let w := (d y).symm v
  have hu : (c u).symm u = 0 := by
    have h₀ := (c u).left_inv (C.source u (mem_ball_self (by linarith [C.radius])))
    rwa [C.center] at h₀
  obtain ⟨A,hA⟩ := h
  have hsrc : HasStrictFDerivAt ((d v).symm ∘ F ∘ c u) A (((c u).symm ∘ c x) t) := by
    rw [show ((c u).symm ∘ c x) t = 0 from hu]
    exact hA
  have hmid : HasStrictFDerivAt ((d v).symm ∘ F ∘ c x)
      (A.comp (C.A x t).toContinuousLinearMap) t := by
    apply (hsrc.comp t (C.transition x t ht)).congr_of_eventuallyEq
    filter_upwards [((c x).continuousAt ht).eventually
      ((c u).eventually_right_inverse (C.center_target u))] with z hz
    simp only [comp_apply,hz]
  have he : d y w = v := (d y).right_inv hy
  have hdst : HasStrictFDerivAt ((d v).symm ∘ d y) (D.A y w).toContinuousLinearMap
      (((d y).symm ∘ F ∘ c x) t) := by
    have hd := D.transition y w ((d y).map_target hy)
    rw [he] at hd
    exact hd
  have h₁ : ContinuousAt (F ∘ c x) t := hc.comp ((c x).continuousAt ht)
  have h₂ : ContinuousAt ((d y).symm ∘ F ∘ c x) t :=
    ((d y).symm.continuousAt hy).comp (f := F ∘ c x) h₁
  refine ⟨_,HasStrictFDerivAt.of_comp_of_leftInverse
    (f'symm := (D.A y w).symm.toContinuousLinearMap) h₂ hdst hmid ?_ (D.A y w).symm_apply_apply⟩
  filter_upwards [h₁.eventually ((d y).eventually_right_inverse hy)] with z hz
  simp only [comp_apply] at hz ⊢
  rw [hz]

theorem smooth_in_charts {z : S}
    (h : ∀ᶠ x in 𝓝 z, ContinuousAt F x ∧ ∃ A : E →L[ℝ] E,
      HasStrictFDerivAt ((d (F x)).symm ∘ F ∘ c x) A 0) :
    ContDiffAt ℝ 1 ((d (F z)).symm ∘ F ∘ c z) 0 := by
  have hz : 0 ∈ (c z).source := C.source _ (mem_ball_self (by linarith [C.radius]))
  have ht : Tendsto (c z) (𝓝 0) (𝓝 z) := by
    have hs := ((c z).continuousAt hz).tendsto
    rwa [C.center] at hs
  have hu := h.self_of_nhds.1.tendsto.comp ht
  apply contDiffAt_of_jet
  filter_upwards [(c z).open_source.eventually_mem hz,ht.eventually h,
    hu.eventually ((d (F z)).open_target.eventually_mem (D.center_target _))] with t ht h₁ h₂
  obtain ⟨A,hA⟩ := strict_in_charts C D ht h₂ h₁.1 h₁.2
  exact ⟨A,jet_delta.mpr hA⟩

end OneSided.UnstableRegular
