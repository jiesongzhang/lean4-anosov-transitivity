module

public import OneSided.JordanStable
public import OneSided.RealHyperbolic
import Mathlib.Tactic.LinearCombination

/-!
# Hyperbolicity and the full complex spectrum

Project a complex eigenvector of the block action to its second
component, or to the first if the second vanishes. Elimination in the
resulting two equations gives the quadratic polynomial of the matrix C.
-/

@[expose] public section
noncomputable section
namespace OneSided.Jordan

variable (A : SL) {z : ℂ}

theorem eigen_project (hz : RealEigenvalue (lift (linear A)).toLinearEquiv.toLinearMap z) :
    RealEigenvalue (realAction A) z := by
  obtain ⟨x,y,hne,hx,hy⟩ := hz
  change lift (linear A) x = _ at hx
  change lift (linear A) y = _ at hy
  rw [lift_apply] at hx hy
  by_cases h : x.snd ≠ 0 ∨ y.snd ≠ 0
  · exact ⟨x.snd,y.snd,h,congrArg WithLp.snd hx,congrArg WithLp.snd hy⟩
  push Not at h
  refine ⟨x.fst,y.fst,?_,?_,?_⟩
  · exact hne.imp (fun hx' he => hx' (space_ext he h.1)) (fun hy' he => hy' (space_ext he h.2))
  · have e := congrArg WithLp.fst hx
    rw [pair_fst,h.1,add_zero] at e
    exact e
  · have e := congrArg WithLp.fst hy
    rw [pair_fst,h.2,add_zero] at e
    exact e

theorem quadratic_root (hz : RealEigenvalue (realAction A) z) :
    z^2 - (trace A : ℂ)*z + 1 = 0 := by
  obtain ⟨x,y,hne,hx,hy⟩ := hz
  change linear A x = _ at hx
  change linear A y = _ at hy
  let u := Complex.mk (x 0) (y 0)
  let w := Complex.mk (x 1) (y 1)
  have eq (i : Fin 2) : (A.val i 0 : ℂ)*u + (A.val i 1 : ℂ)*w =
      z * Complex.mk (x i) (y i) := by
    have ex := congrArg (fun v : Plane => v i) hx
    have ey := congrArg (fun v : Plane => v i) hy
    apply Complex.ext <;> simp [u,w,linear_apply] at ex ey ⊢ <;> linarith
  have h₀ : (A.val 0 0 : ℂ)*u + (A.val 0 1 : ℂ)*w = z*u := eq 0
  have h₁ : (A.val 1 0 : ℂ)*u + (A.val 1 1 : ℂ)*w = z*w := eq 1
  have hd : (A.val 0 0 : ℂ)*A.val 1 1 - (A.val 0 1 : ℂ)*A.val 1 0 = 1 := by
    have h := A.property
    rw [Matrix.det_fin_two] at h
    exact_mod_cast h
  simp only [trace,Complex.ofReal_add,Complex.ofReal_intCast]
  by_cases hu : u = 0
  · have hw : w ≠ 0 := by
      intro hw
      have ex : x = 0 := plane_ext (congrArg Complex.re hu) (congrArg Complex.re hw)
      have ey : y = 0 := plane_ext (congrArg Complex.im hu) (congrArg Complex.im hw)
      exact hne.elim (fun h => h ex) (fun h => h ey)
    apply (mul_eq_zero_iff_left hw).mp
    linear_combination ((A.val 0 0 : ℂ)-z)*h₁ - (A.val 1 0 : ℂ)*h₀ - w*hd
  · apply (mul_eq_zero_iff_left hu).mp
    linear_combination ((A.val 1 1 : ℂ)-z)*h₀ - (A.val 0 1 : ℂ)*h₁ - u*hd

theorem eigen_real {v : Plane} {r : ℝ} (hv : v ≠ 0) (he : linear A v = r • v) :
    RealEigenvalue (lift (linear A)).toLinearEquiv.toLinearMap r := by
  refine ⟨pair v 0,0,Or.inl (fun h => hv (congrArg WithLp.fst h)),?_,?_⟩
  · change lift (linear A) (pair v 0) = _
    rw [lift_apply]
    apply space_ext <;> simp [he]
  · simp


namespace Spectrum
variable {A} (D : Spectrum A)

theorem trace_eq : (trace A : ℂ) = (D.r : ℂ) + (D.r : ℂ)⁻¹ := by
  have hz := quadratic_root A (eigen_project A (eigen_real A D.v_ne D.stable))
  have hn : (D.r : ℂ) ≠ 0 := by exact_mod_cast D.pos.ne'
  field_simp
  linear_combination -hz

theorem eigenvalues (z : ℂ) :
    RealEigenvalue (lift (linear A)).toLinearEquiv.toLinearMap z ↔
      z = (D.r : ℂ) ∨ z = ((D.r⁻¹ : ℝ) : ℂ) := by
  constructor
  · intro h
    have hz := quadratic_root A (eigen_project A h)
    rw [D.trace_eq] at hz
    rw [Complex.ofReal_inv,← sub_eq_zero,← sub_eq_zero (a := z) (b := (D.r:ℂ)⁻¹),← mul_eq_zero]
    have hn : (D.r : ℂ) ≠ 0 := by exact_mod_cast D.pos.ne'
    linear_combination hz + (mul_inv_cancel₀ hn)
  · rintro (rfl|rfl)
    · exact eigen_real A D.v_ne D.stable
    · exact eigen_real A D.w_ne D.unstable

theorem moduli {z : ℂ} (h : RealEigenvalue (lift (linear A)).toLinearEquiv.toLinearMap z) :
    ‖z‖ = D.r ∨ ‖z‖ = D.r⁻¹ := by
  rcases (D.eigenvalues z).mp h with rfl|rfl
  · exact Or.inl (by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos D.pos])
  · exact Or.inr (by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr D.pos)])

include D in
theorem hyperbolic : LiftHyperbolic (lift (linear A)).toLinearEquiv.toLinearMap := by
  intro z h
  rcases D.moduli h with e|e
  · exact e ▸ D.lt.ne
  · exact e ▸ (one_lt_inv₀ D.pos |>.mpr D.lt).ne'

theorem stable_rate (z : ℂ) (h : RealEigenvalue (lift (linear A)).toLinearEquiv.toLinearMap z)
    (hs : ‖z‖ < 1) : ‖z‖ = D.r :=
  (D.moduli h).resolve_right (fun e =>
    (one_lt_inv₀ D.pos |>.mpr D.lt).not_ge (e ▸ hs.le))

end Spectrum
end OneSided.Jordan
