module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# An additive character from a symmetric product in exponential coordinates

Let m be a C¹ group law in coordinates where lines are one-parameter
subgroups. Suppose p is a real linear functional whose value on a product
is independent of the order. We show p is additive for the group law.
This avoids using a Baker–Campbell–Hausdorff series for the group law.
-/

@[expose] public section

namespace OneSided.LogCoordinates
open Filter Topology

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A function continuous at zero and invariant under doubling is constant. -/
theorem eq_at_zero_of_doubling {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (d : W → Y) (hd : ContinuousAt d 0) (h : ∀ x, d (x + x) = d x) (x : W) :
    d x = d 0 := by
  have hseq (n : ℕ) : d (((2 : ℝ)⁻¹) ^ n • x) = d x := by
    induction n with
    | zero => rw [pow_zero, one_smul]
    | succ n ih =>
      rw [← h, ← two_smul ℝ, smul_smul, pow_succ', ← mul_assoc, mul_inv_cancel₀ two_ne_zero,
        one_mul, ih]
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ (2 : ℝ)⁻¹ by norm_num) (by norm_num)).smul_const x
  rw [zero_smul] at ht
  exact tendsto_nhds_unique (tendsto_const_nhds.congr'
    (Eventually.of_forall fun n => (hseq n).symm)) (hd.tendsto.comp ht)

theorem deriv_at_of_shift {f : ℝ → W} {v : W} {s : ℝ}
    (h : HasDerivAt (fun t => f (s + t)) v 0) : HasDerivAt f v s := by
  simpa only [hasDerivAt_iff_tendsto_slope_zero, add_zero, zero_add] using h

theorem affine_increment {f : ℝ → ℝ} {v : ℝ} (h : ∀ t, HasDerivAt f v t) :
    f 1 = f 0 + v := by
  have hzero (t : ℝ) : HasDerivAt (fun s => f s - s * v) 0 t := by
    have hh := (h t).sub ((hasDerivAt_id' t).mul_const v)
    rw [one_mul, sub_self] at hh
    exact hh
  have he := is_const_of_deriv_eq_zero (fun t => (hzero t).differentiableAt)
    (fun t => (hzero t).deriv) 1 0
  simpa only [one_mul, zero_mul, sub_zero, sub_eq_iff_eq_add] using he

theorem deriv_line (y : W) : HasDerivAt (fun t : ℝ => t • y) y 0 := by
  simpa only [one_smul] using (hasDerivAt_id' (0 : ℝ)).smul_const y

/-- The two partial derivatives of a symmetric function agree on the
diagonal. If its diagonal values are twice p, each partial equals p. -/
theorem symmetric_partial (q : W × W → ℝ) (hq : Differentiable ℝ q)
    (p : W →L[ℝ] ℝ) (hsym : ∀ x y, q (x, y) = q (y, x))
    (hdiag : ∀ x, q (x, x) = p x + p x) (x y : W) :
    fderiv ℝ q (x, x) (0, y) = p y := by
  let D := fderiv ℝ q (x, x)
  have hl : HasDerivAt (fun t : ℝ => x + t • y) y 0 :=
    (deriv_line y).const_add x
  have hD := (hq (x, x)).hasFDerivAt
  have h0 := hD.comp_hasDerivAt_of_eq 0 ((hasDerivAt_const 0 x).prodMk hl) (by simp)
  have h1 := hD.comp_hasDerivAt_of_eq 0 (hl.prodMk (hasDerivAt_const 0 x)) (by simp)
  have he : D (0, y) = D (y, 0) :=
    h0.unique (h1.congr_of_eventuallyEq (Eventually.of_forall fun t => hsym x (x + t • y)))
  have h2 := hD.comp_hasDerivAt_of_eq 0 (hl.prodMk hl) (by simp)
  have hp := p.hasFDerivAt.comp_hasDerivAt 0 hl
  have he' : D (y, y) = p y + p y :=
    h2.unique ((hp.add hp).congr_of_eventuallyEq (Eventually.of_forall fun t => hdiag (x + t • y)))
  rw [show (y, y) = ((0 : W), y) + (y, 0) by simp, map_add, ← he] at he'
  change D (0, y) = p y
  linarith

/-- Associativity moves the partial derivative at the diagonal to a
partial derivative on an axis. Its base point doubles in the process. -/
theorem axis_derivative (m : W × W → W) (hm : ContDiff ℝ 1 m)
    (hassoc : ∀ x y z, m (x, m (y, z)) = m (m (x, y), z))
    (hzero : ∀ x, m (x, 0) = x) (hzero' : ∀ x, m (0, x) = x)
    (hdiag : ∀ x, m (x, x) = x + x) (p : W →L[ℝ] ℝ)
    (hsym : ∀ x y, p (m (x, y)) = p (m (y, x))) (x y : W) :
    HasDerivAt (fun t : ℝ => p (m (x, t • y))) (p y) 0 := by
  let q := p ∘ m
  have hq : ContDiff ℝ 1 q := p.contDiff.comp hm
  let d (z : W) := fderiv ℝ q (z, 0) (0, y)
  have hd : Continuous d :=
    ((hq.continuous_fderiv one_ne_zero).comp (continuous_id.prodMk continuous_const)).clm_apply
      continuous_const
  have ha (z : W) : HasDerivAt (fun t : ℝ => q (z, t • y)) (d z) 0 :=
    ((hq.differentiable one_ne_zero) (z, 0)).hasFDerivAt.comp_hasDerivAt_of_eq 0
      ((hasDerivAt_const 0 z).prodMk (deriv_line y)) (by simp)
  have hdbl (z : W) : d (z + z) = d z := by
    have hin := ((hm.differentiable one_ne_zero) (z, 0)).hasFDerivAt.comp_hasDerivAt_of_eq 0
      ((hasDerivAt_const 0 z).prodMk (deriv_line y)) (by simp)
    have hout := ((hq.differentiable one_ne_zero) (z, z)).hasFDerivAt.comp_hasDerivAt_of_eq 0
      ((hasDerivAt_const 0 z).prodMk hin) (by simp [hzero])
    rw [symmetric_partial q (hq.differentiable one_ne_zero) p hsym
      (fun u => by simp [q, hdiag])] at hout
    have hsingle := p.hasFDerivAt.comp_hasDerivAt 0 hin
    have he : d (z + z) = p (fderiv ℝ m (z, 0) (0, y)) := by
      apply (ha (z + z)).unique
      apply hout.congr_of_eventuallyEq
      exact Eventually.of_forall fun t => by simp [q, hassoc, hdiag]
    exact he.trans (hsingle.unique (ha z))
  have hd0 : d 0 = p y :=
    (ha 0).unique ((p.hasFDerivAt.comp_hasDerivAt 0 (deriv_line y)).congr_of_eventuallyEq
      (Eventually.of_forall fun t => by simp [q, hzero']))
  have h := ha x
  rw [eq_at_zero_of_doubling d hd.continuousAt hdbl x, hd0] at h
  exact h

/-- Every linear functional symmetric in products is additive in products
for a C¹ group law written in one-parameter coordinates. -/
theorem character_of_symmetric (m : W × W → W) (hm : ContDiff ℝ 1 m)
    (hassoc : ∀ x y z, m (x, m (y, z)) = m (m (x, y), z))
    (hzero : ∀ x, m (x, 0) = x) (hzero' : ∀ x, m (0, x) = x)
    (hline : ∀ y (s t : ℝ), m (s • y, t • y) = (s + t) • y)
    (p : W →L[ℝ] ℝ) (hsym : ∀ x y, p (m (x, y)) = p (m (y, x))) (x y : W) :
    p (m (x, y)) = p x + p y := by
  have hdiag (z : W) : m (z, z) = z + z := by
    simpa only [one_smul, add_smul] using hline z 1 1
  have h (s : ℝ) : HasDerivAt (fun t : ℝ => p (m (x, t • y))) (p y) s := by
    apply deriv_at_of_shift
    apply (axis_derivative m hm hassoc hzero hzero' hdiag p hsym (m (x, s • y)) y).congr_of_eventuallyEq
    exact Eventually.of_forall fun t => by simp only [← hassoc, hline]
  simpa only [one_smul, zero_smul, hzero] using affine_increment h

end OneSided.LogCoordinates
