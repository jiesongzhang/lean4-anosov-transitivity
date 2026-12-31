module

public import OneSided.VectorModelTrotter
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.Module

/-!
# Left translations have Jacobian one in nilpotent exponential coordinates

Differentiating the square of a product gives the relation between the
derivatives at x and at 2x. The correction is the average of the
identity and an inner automorphism. Unipotence forces its determinant
to be one. Continuity at zero and associativity finish the argument.
-/

@[expose] public section
noncomputable section

namespace OneSided.LogCoordinates
open Filter Module

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Partial derivative of the product in the second variable. -/
def leftDerivative (m : W × W → W) (x y : W) : W →L[ℝ] W :=
  (fderiv ℝ m (x, y)).comp (ContinuousLinearMap.inr ℝ W W)

theorem has_leftDerivative (m : W × W → W) (hm : ContDiff ℝ 1 m) (x y : W) :
    HasFDerivAt (fun z => m (x, z)) (leftDerivative m x y) y :=
  ((hm.differentiable one_ne_zero) (x, y)).hasFDerivAt.comp y
    ((hasFDerivAt_const (𝕜 := ℝ) x y).prodMk (hasFDerivAt_id (𝕜 := ℝ) y))

theorem leftDerivative_line (m : W × W → W) (hm : ContDiff ℝ 1 m) (x v : W) :
    HasDerivAt (fun t : ℝ => m (x, t • v)) (leftDerivative m x 0 v) 0 :=
  (has_leftDerivative m hm x 0).comp_hasDerivAt_of_eq 0 (deriv_line v) (by simp)

variable [FiniteDimensional ℝ W]

private theorem det_midpoint (C : End ℝ W) (hc : IsNilpotent (C - 1)) :
    LinearMap.det ((2 : ℝ)⁻¹ • (C + 1)) = 1 := by
  let B := (2 : ℝ)⁻¹ • (C + 1)
  have h : IsNilpotent (B - 1) := by
    rw [show B - 1 = (2 : ℝ)⁻¹ • (C - 1) by unfold B; module]
    exact hc.smul _
  have he := LinearMap.eval_charpoly (-(B - 1)) 1
  rw [h.neg.charpoly_eq_X_pow_finrank, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
    map_one, sub_neg_eq_add, add_sub_cancel] at he
  exact he.symm

theorem leftDerivative_det_axis (m : W × W → W) (hm : ContDiff ℝ 1 m)
    (hl : ∀ x, m (x, 0) = x) (hr : ∀ x, m (0, x) = x)
    (hsq : ∀ x, ∃ C : End ℝ W, IsNilpotent (C - 1) ∧
      ∀ y, m (x, y) + m (x, y) = m (x + x, m (C y, y))) (x : W) :
    (leftDerivative m x 0).det = 1 := by
  let J (z : W) := leftDerivative m z 0
  have hc : Continuous J :=
    ((hm.continuous_fderiv one_ne_zero).comp (continuous_id.prodMk continuous_const)).clm_comp
      continuous_const
  have hd (z : W) : (J (z + z)).det = (J z).det := by
    obtain ⟨C,hC,hs⟩ := hsq z
    have he : (J z).toLinearMap =
        (J (z + z)).toLinearMap * ((2 : ℝ)⁻¹ • (C + 1)) := by
      ext v
      have hi := product_deriv m (hm.differentiable one_ne_zero _) hl hr (C v) v
      have ho := (has_leftDerivative m hm (z + z) 0).comp_hasDerivAt_of_eq 0 hi
        (by simp [hl])
      have ha := leftDerivative_line m hm z v
      have eq : J z v + J z v = J (z + z) (C v + v) := by
        apply (ha.add ha).unique
        apply ho.congr_of_eventuallyEq
        exact Eventually.of_forall fun t => by simp only [Pi.add_apply, Function.comp_apply, hs, map_smul]
      change J z v = J (z + z) ((2 : ℝ)⁻¹ • (C v + v))
      rw [map_smul, eq_inv_smul_iff₀ two_ne_zero, two_smul, eq]
    change LinearMap.det (J (z + z)).toLinearMap = LinearMap.det (J z).toLinearMap
    rw [he, map_mul, det_midpoint C hC, mul_one]
  have h0 : (J 0).toLinearMap = 1 := by
    ext v
    exact (leftDerivative_line m hm 0 v).unique
      ((deriv_line v).congr_of_eventuallyEq (Eventually.of_forall fun t => hr (t • v)))
  change (J x).det = 1
  rw [eq_at_zero_of_doubling (fun z => (J z).det)
    (ContinuousLinearMap.continuous_det.comp hc).continuousAt hd x]
  change LinearMap.det (J 0).toLinearMap = 1
  rw [h0, map_one]

/-- A nilpotent exponential group law has left Jacobian one everywhere. -/
theorem leftDerivative_det (m : W × W → W) (hm : ContDiff ℝ 1 m)
    (hl : ∀ x, m (x, 0) = x) (hr : ∀ x, m (0, x) = x)
    (hassoc : ∀ x y z, m (x, m (y, z)) = m (m (x, y), z))
    (hsq : ∀ x, ∃ C : End ℝ W, IsNilpotent (C - 1) ∧
      ∀ y, m (x, y) + m (x, y) = m (x + x, m (C y, y))) (x y : W) :
    (leftDerivative m x y).det = 1 := by
  have he : (leftDerivative m x y).toLinearMap * (leftDerivative m y 0).toLinearMap =
      (leftDerivative m (m (x, y)) 0).toLinearMap := by
    ext v
    have h := (has_leftDerivative m hm x y).comp_hasDerivAt_of_eq 0
      (leftDerivative_line m hm y v) (by simp [hl])
    exact h.unique ((leftDerivative_line m hm (m (x, y)) v).congr_of_eventuallyEq
      (Eventually.of_forall fun t => hassoc x y (t • v)))
  have hdet (z : W) : LinearMap.det (leftDerivative m z 0).toLinearMap = 1 :=
    leftDerivative_det_axis m hm hl hr hsq z
  have h := congrArg LinearMap.det he
  rw [map_mul, hdet, hdet, mul_one] at h
  exact h

end OneSided.LogCoordinates
