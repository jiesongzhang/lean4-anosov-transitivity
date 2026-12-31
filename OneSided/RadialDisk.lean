module

public import OneSided.RadialCutoff
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# A smooth source disk from near-isometric coordinates

Only the distance from the center and the norm of a chart transition
are needed. The cutoff is radial in the coordinate space. The intrinsic
distance itself may be nonsmooth. A guard forces zero outside the chart
without any assumptions on a chart's values off its domain.
-/

@[expose] public section

open Metric Set Topology Function Filter
open scoped NNReal

namespace OneSided

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {S Y : Type} [MetricSpace S] [MetricSpace Y] {x : S} {r : ℝ}
  {c : S → OpenPartialHomeomorph E S}

/-- Geometry of one coordinate neighborhood on the source. -/
structure RadialGeometry (x : S) (r : ℝ) (c : S → OpenPartialHomeomorph E S) : Prop where
  radius : 0 < r
  source : ∀ u ∈ closedBall x r, 0 ∈ (c u).source ∧ c u 0 = u
  fit : ∀ u ∈ closedBall x r,
    31/32 * dist u x ≤ ‖(c x).symm u‖ ∧ ‖(c x).symm u‖ ≤ 33/32 * dist u x
  transition : ∀ u ∈ closedBall x r, ∃ A : E →L[ℝ] E,
    HasStrictFDerivAt ((c x).symm ∘ c u) A 0 ∧ ‖A‖ ≤ 9/8

namespace RadialGeometry

open RadialCutoff

variable (R : RadialGeometry x r c)

/-- Shift the scalar profile out by 1/64 to account for the upper
distance bound in the chart. -/
noncomputable def cut (x : S) (r : ℝ) (c : S → OpenPartialHomeomorph E S) (u : S) : ℝ :=
  profile (max ‖(c x).symm u‖ (31/32 * dist u x) / r - 1/64)

include R

theorem plateau (u : S) (hu : u ∈ closedBall x (r / 2)) : cut x r c u = 1 := by
  have hr := R.radius
  have ht := R.fit u (closedBall_subset_closedBall (half_le_self hr.le) hu)
  apply profile_one
  rw [max_eq_left ht.1, sub_le_iff_le_add, div_le_iff₀ hr]
  linarith [mem_closedBall.mp hu, ht.2]

theorem vanishes (u : S) (hu : 61/62 * r ≤ dist u x) : cut x r c u = 0 := by
  apply profile_zero
  rw [le_sub_iff_add_le, le_div_iff₀ R.radius]
  exact le_trans (by linarith : _ ≤ 31/32 * dist u x) (le_max_right _ _)

theorem support : closure {u | 0 < cut x r c u} ⊆ ball x r := by
  apply Subset.trans _ (closedBall_subset_ball (x := x) (show 61/62 * r < r by linarith [R.radius]))
  apply closure_minimal _ isClosed_closedBall
  intro u hu
  apply mem_closedBall.mpr
  exact le_of_not_gt (fun h => (show 0 < cut x r c u from hu).ne' (R.vanishes u h.le))

private theorem exterior {u : S} (hu : r ≤ dist u x) :
    (fun _ => (0 : ℝ)) =ᶠ[𝓝 u] cut x r c := by
  have h : 61/62 * r < dist u x := by linarith [R.radius]
  have hc : Continuous (fun v => dist v x) := continuous_id.dist continuous_const
  filter_upwards [hc.continuousAt.tendsto.eventually (lt_mem_nhds h)] with v hv
  exact (R.vanishes v hv.le).symm

/-- The gradient estimate on the annulus is a chain rule calculation.
Where the norm is singular the profile is locally constant. -/
theorem gradient (u : S) (hu : u ∈ closedBall x r) :
    ∃ A : E →L[ℝ] ℝ, HasStrictFDerivAt (cut x r c ∘ c u) A 0 ∧ ‖A‖ ≤ 3 / r := by
  have hr := R.radius
  have hc : Tendsto (c u) (𝓝 0) (𝓝 u) := by
    have ht := ((c u).continuousAt (R.source u hu).1).tendsto
    rwa [(R.source u hu).2] at ht
  have hzero : ‖(0 : E →L[ℝ] ℝ)‖ ≤ 3 / r := by rw [norm_zero]; positivity
  rcases lt_or_ge (dist u x) r with hint|he
  · have hφ := R.transition u hu
    obtain ⟨T,hT,ht⟩ := hφ
    let φ := (c x).symm ∘ c u
    let h (v : E) := ‖φ v‖ / r - 1/64
    have heq : profile ∘ h =ᶠ[𝓝 0] cut x r c ∘ c u := by
      filter_upwards [hc.eventually (isOpen_ball.eventually_mem (mem_ball.mpr hint))] with v hv
      simp only [comp_apply, cut, max_eq_left (R.fit _ (ball_subset_closedBall hv)).1, h, φ]
    by_cases hz : φ 0 = 0
    · have hcont : ContinuousAt h 0 :=
        ((hT.continuousAt.norm.div_const r).sub continuousAt_const)
      have h₀ : h 0 < 1 / 2 := by unfold h; rw [hz, norm_zero, zero_div]; norm_num
      refine ⟨0, (hasStrictFDerivAt_const (𝕜 := ℝ) 1 (0 : E)).congr_of_eventuallyEq ?_, hzero⟩
      apply EventuallyEq.trans _ heq
      filter_upwards [hcont.tendsto.eventually (gt_mem_nhds h₀)] with v hv
      exact (profile_one hv.le).symm
    have hn := (contDiffAt_norm ℝ (n := 1) hz).hasStrictFDerivAt_fderiv one_ne_zero
    let N := fderiv ℝ norm (φ 0)
    have hb : ‖N‖ ≤ 1 := by
      simpa only [N, NNReal.coe_one] using
        (norm_fderiv_le_of_lipschitz ℝ (x₀ := φ 0) lipschitzWith_one_norm)
    have hd : HasStrictFDerivAt h (r⁻¹ • N.comp T) 0 := by
      simpa only [h, φ, div_eq_mul_inv, comp_apply] using!
        (((hn.comp 0 hT).mul_const r⁻¹).sub_const (1/64))
    have hd' := (profile_deriv (h 0)).comp_hasStrictFDerivAt 0 hd
    refine ⟨_,hd'.congr_of_eventuallyEq heq,?_⟩
    have h₁ : ‖slope (h 0)‖ ≤ 8 / 3 := by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨(slope_range _).1, (slope_range _).2.trans (by norm_num)⟩
    have h₂ : ‖N.comp T‖ ≤ 9 / 8 :=
      (N.opNorm_comp_le T).trans ((mul_le_of_le_one_left (norm_nonneg _) hb).trans ht)
    rw [norm_smul, norm_smul, Real.norm_eq_abs (r⁻¹), abs_of_pos (inv_pos.mpr hr)]
    apply (mul_le_mul h₁ (mul_le_mul_of_nonneg_left h₂ (by positivity))
      (by positivity) (by positivity)).trans
    exact le_of_eq (by ring)
  · exact ⟨0, (hasStrictFDerivAt_const (𝕜 := ℝ) 0 (0 : E)).congr_of_eventuallyEq
      ((R.exterior he).comp_tendsto hc), hzero⟩

theorem smooth (u : S) (hu : u ∈ closedBall x r) :
    let D := fderiv ℝ (cut x r c ∘ c u) 0
    HasStrictFDerivAt (cut x r c ∘ c u) D 0 ∧ ‖D‖ ≤ 3 / r := by
  obtain ⟨A,hd,hb⟩ := R.gradient u hu
  dsimp only
  rw [hd.hasFDerivAt.fderiv]
  exact ⟨hd,hb⟩

theorem continuous_cut : Continuous (cut x r c) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  by_cases hu : u ∈ closedBall x r
  · have h := (R.smooth u hu).1.continuousAt
    rw [ContinuousAt, comp_apply, (R.source u hu).2, ← Filter.tendsto_map'_iff,
      (c u).map_nhds_eq (R.source u hu).1, (R.source u hu).2] at h
    exact h
  · exact continuousAt_const.congr (R.exterior (le_of_not_ge (mt mem_closedBall.mpr hu)))

/-- Construct the disk without a cutoff, a gradient, a support condition
or a derivative bound as extra inputs. -/
noncomputable def disk {d : ℕ} {f : S → Y}
    (dim : Module.finrank ℝ E = d) (frame : (Fin d → ℝ) ≃L[ℝ] E)
    (dst : Y → OpenPartialHomeomorph Y E)
    (target : ∀ y, y ∈ (dst y).source ∧ dst y y = 0)
    (metric : ∀ y, ∃ U ∈ 𝓝 y, LipschitzOnWith (9/8) (dst y) U)
    (cont : ContinuousOn f (closedBall x r)) (T : S → E ≃L[ℝ] E)
    (deriv : ∀ u ∈ closedBall x r, HasStrictFDerivAt (dst (f u) ∘ f ∘ c u)
      (T u).toContinuousLinearMap 0) : SmoothDisk d E x r f where
  radius := R.radius
  dim := dim
  frame := frame
  src := c
  dst := dst
  source := R.source
  target := target
  metric := metric
  cont := cont
  T := T
  deriv := deriv
  χ := cut x r c
  upper := fun _ => profile_le _
  one := R.plateau
  support := R.support
  grad := fun u => fderiv ℝ (cut x r c ∘ c u) 0
  smooth := fun u hu => (R.smooth u hu).1
  slope := fun u hu => (R.smooth u hu).2

end RadialGeometry

end OneSided
