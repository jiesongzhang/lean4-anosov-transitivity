module

public import OneSided.CutoffDisk
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# A radial cutoff with room to spare at the boundary

The derivative of the scalar profile is a trapezoid supported on
[1/2, 15/16]. Its height is 8/3. A radial derivative bound of 9/8
in each orthonormal frame therefore gives the required 3/r. There
is no differentiability requirement for the distance at the center.
-/

@[expose] public section

open Metric Filter Topology Set Function Asymptotics

namespace OneSided.RadialCutoff

noncomputable def square (t : ℝ) := (max t 0)^2

private theorem square_zero : HasStrictDerivAt square 0 0 := by
  have h : HasStrictFDerivAt square (0 : ℝ →L[ℝ] ℝ) 0 := by
    apply HasStrictFDerivAt.of_isLittleO
    apply IsLittleO.of_bound
    intro c hc
    have ht : Continuous (fun p : ℝ × ℝ => |max p.1 0 + max p.2 0|) := by fun_prop
    have hx : |max (0 : ℝ) 0 + max (0 : ℝ) 0| < c := by simpa
    filter_upwards [ht.continuousAt.eventually (gt_mem_nhds hx)] with p hp
    change |max p.1 0 + max p.2 0| < c at hp
    simp only [square, zero_apply, sub_zero, Real.norm_eq_abs]
    rw [sq_sub_sq, abs_mul]
    exact mul_le_mul hp.le (abs_max_sub_max_le_abs _ _ _) (abs_nonneg _) hc.le
  exact h.hasStrictDerivAt

private theorem square_deriv (x : ℝ) : HasStrictDerivAt square (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with hx|rfl|hx
  · rw [max_eq_right hx.le, mul_zero]
    apply (hasStrictDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hx] with z hz
    simp [square, max_eq_right hz.le]
  · simpa using square_zero
  · rw [max_eq_left hx.le]
    have h : HasStrictDerivAt (fun z : ℝ => z^2) (2 * x) x := by
      simpa using! (hasStrictDerivAt_id x).pow 2
    apply h.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with z hz
    simp [square, max_eq_left hz.le]

private theorem shifted_deriv (a x : ℝ) :
    HasStrictDerivAt (fun t => square (t - a)) (2 * max (x - a) 0) x := by
  have hs : HasStrictDerivAt (fun t => t - a) 1 x := by
    simpa using! (hasStrictDerivAt_id x).sub (hasStrictDerivAt_const x a)
  simpa only [mul_one] using! (square_deriv (x - a)).comp x hs

/-- The profile is equal to one on the half disk and vanishes from
radius 15/16 onward. -/
noncomputable def profile (t : ℝ) : ℝ := 1 - (64/3) *
  ((square (t - 1/2) - square (t - 9/16)) -
    (square (t - 7/8) - square (t - 15/16)))

noncomputable def slope (t : ℝ) : ℝ := -((64/3) *
  ((2 * max (t - 1/2) 0 - 2 * max (t - 9/16) 0) -
    (2 * max (t - 7/8) 0 - 2 * max (t - 15/16) 0)))

theorem profile_deriv (t : ℝ) : HasStrictDerivAt profile (slope t) t :=
  ((((shifted_deriv (1/2) t).sub (shifted_deriv (9/16) t)).sub
    ((shifted_deriv (7/8) t).sub (shifted_deriv (15/16) t))).const_mul (64/3)).const_sub 1

theorem slope_range (t : ℝ) : -(8/3) ≤ slope t ∧ slope t ≤ 0 := by
  unfold slope
  rcases le_total t (1/2) with h|h
  · rw [max_eq_right (by linarith : t - 1/2 ≤ 0),
      max_eq_right (by linarith : t - 9/16 ≤ 0),
      max_eq_right (by linarith : t - 7/8 ≤ 0),
      max_eq_right (by linarith : t - 15/16 ≤ 0)]
    norm_num
  rw [max_eq_left (by linarith : 0 ≤ t - 1/2)]
  rcases le_total t (9/16) with h'|h'
  · rw [max_eq_right (by linarith : t - 9/16 ≤ 0),
      max_eq_right (by linarith : t - 7/8 ≤ 0),
      max_eq_right (by linarith : t - 15/16 ≤ 0)]
    constructor <;> linarith
  rw [max_eq_left (by linarith : 0 ≤ t - 9/16)]
  rcases le_total t (7/8) with h''|h''
  · rw [max_eq_right (by linarith : t - 7/8 ≤ 0),
      max_eq_right (by linarith : t - 15/16 ≤ 0)]
    constructor <;> linarith
  rw [max_eq_left (by linarith : 0 ≤ t - 7/8)]
  rcases le_total t (15/16) with h₃|h₃
  · rw [max_eq_right (by linarith : t - 15/16 ≤ 0)]
    constructor <;> linarith
  rw [max_eq_left (by linarith : 0 ≤ t - 15/16)]
  constructor <;> linarith

theorem profile_one {t : ℝ} (ht : t ≤ 1 / 2) : profile t = 1 := by
  unfold profile square
  rw [max_eq_right (by linarith : t - 1/2 ≤ 0), max_eq_right (by linarith : t - 9/16 ≤ 0),
    max_eq_right (by linarith : t - 7/8 ≤ 0), max_eq_right (by linarith : t - 15/16 ≤ 0)]
  norm_num

theorem profile_zero {t : ℝ} (ht : 15 / 16 ≤ t) : profile t = 0 := by
  unfold profile square
  rw [max_eq_left (by linarith : 0 ≤ t - 1/2), max_eq_left (by linarith : 0 ≤ t - 9/16),
    max_eq_left (by linarith : 0 ≤ t - 7/8), max_eq_left (by linarith : 0 ≤ t - 15/16)]
  ring

theorem profile_antitone : Antitone profile := by
  apply antitone_of_deriv_nonpos (fun x => (profile_deriv x).hasDerivAt.differentiableAt)
  intro x
  rw [(profile_deriv x).hasDerivAt.deriv]
  exact (slope_range x).2

theorem profile_le (t : ℝ) : profile t ≤ 1 := by
  rcases le_total t (1/2) with h|h
  · exact (profile_one h).le
  · exact (profile_antitone h).trans_eq (profile_one le_rfl)

end OneSided.RadialCutoff
