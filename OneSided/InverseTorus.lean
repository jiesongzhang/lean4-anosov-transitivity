module

public import OneSided.TorusClassification
public import OneSided.Spectral
import Mathlib.Tactic.Module

/-!
# The expanding-spectrum version of the classification

Inverting a conjugacy for the inverse dynamics gives a model for the original
map. The lift in the conclusion is the forward lift, so that its expanding
eigenvalues have common modulus greater than one.
-/

@[expose] public section

open Function Filter
namespace OneSided

theorem RealEigenvalue.inverse {V : Type*} [AddCommGroup V] [Module ℝ V]
    {L : V ≃ₗ[ℝ] V} {z : ℂ} (hz : RealEigenvalue L.toLinearMap z) :
    RealEigenvalue L.symm.toLinearMap z⁻¹ := by
  obtain ⟨x, y, h, hx, hy⟩ := hz
  change L x = _ at hx
  change L y = _ at hy
  have hn : z ≠ 0 := by
    rintro rfl
    simp at hx hy
    exact h.elim (fun h' ↦ h' hx) (fun h' ↦ h' hy)
  have hr : (z⁻¹).re * z.re - (z⁻¹).im * z.im = 1 := by
    rw [← Complex.mul_re, inv_mul_cancel₀ hn, Complex.one_re]
  have hi : (z⁻¹).re * z.im + (z⁻¹).im * z.re = 0 := by
    rw [← Complex.mul_im, inv_mul_cancel₀ hn, Complex.one_im]
  refine ⟨x, y, h, ?_, ?_⟩
  · apply L.injective
    change L (L.symm x) = _
    rw [L.apply_symm_apply, map_sub, map_smul, map_smul, hx, hy]
    calc
      x = ((z⁻¹).re * z.re - (z⁻¹).im * z.im) • x -
          ((z⁻¹).re * z.im + (z⁻¹).im * z.re) • y := by rw [hr, hi, one_smul, zero_smul, sub_zero]
      _ = _ := by module
  · apply L.injective
    change L (L.symm y) = _
    rw [L.apply_symm_apply, map_add, map_smul, map_smul, hx, hy]
    calc
      y = ((z⁻¹).re * z.im + (z⁻¹).im * z.re) • x +
          ((z⁻¹).re * z.re - (z⁻¹).im * z.im) • y := by rw [hr, hi, zero_smul, one_smul, zero_add]
      _ = _ := by module

variable {X : Type*} [TopologicalSpace X] {f : X ≃ₜ X}
    {n : ℕ} {Δ : Type*} [Group Δ] {r : ℝ}

theorem Mixing.of_inverse {M : Type} [MetricSpace M] {f : M ≃ₜ M}
    (h : Mixing f.symm) : Mixing f := by
  intro U V hu u hv v
  filter_upwards [h V U hv v hu u] with n hn
  obtain ⟨x,hx,hy⟩ := hn
  refine ⟨_,hy,?_⟩
  rwa [(show LeftInverse (⇑f) (⇑f.symm) from f.right_inv).iterate n]

/-- The forward toral lift obtained from the inverse classification. -/
theorem TorusClassification.forward_of_inverse (C : TorusClassification f.symm n Δ r)
    (hr : 0 < r) (hr' : r < 1) :
    1 < r⁻¹ ∧
    (∀ v, IntegerPoint (C.lift.symm v) ↔ IntegerPoint v) ∧
    LiftHyperbolic C.lift.symm.toLinearEquiv.toLinearMap ∧
    (∀ z, RealEigenvalue C.lift.symm.toLinearEquiv.toLinearMap z → 1 < ‖z‖ → ‖z‖ = r⁻¹) ∧
    (∀ v, C.toral.symm (modOne v) = modOne (C.lift.symm v)) ∧
    (∀ t, C.model.symm (Orbit.mk C.action t) = Orbit.mk C.action (C.toral.symm t)) ∧
    (∀ x, C.conj (f x) = C.model.symm (C.conj x)) := by
  refine ⟨one_lt_inv₀ hr |>.mpr hr', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    simpa using (C.integral (C.lift.symm v)).symm
  · intro z hz he
    have hh := C.hyperbolic z⁻¹ (RealEigenvalue.inverse hz)
    exact hh (by rw [norm_inv, he, inv_one])
  · intro z hz hgt
    have hs := C.stable z⁻¹ (RealEigenvalue.inverse hz)
      (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hgt)
    rw [norm_inv] at hs
    rw [← hs, inv_inv]
  · intro v
    apply C.toral.injective
    rw [C.toral.apply_symm_apply, C.linear_lift, C.lift.apply_symm_apply]
  · intro t
    apply C.model.injective
    rw [C.model.apply_symm_apply, C.descends, C.toral.apply_symm_apply]
  · intro x
    apply C.model.injective
    rw [C.model.apply_symm_apply, ← C.conjugacy, f.symm_apply_apply]

end OneSided
