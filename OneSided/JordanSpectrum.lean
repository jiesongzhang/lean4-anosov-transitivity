module

public import OneSided.JordanIntegral
public import OneSided.JordanBounds
public import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Positive reciprocal eigenvalues

Both hypotheses occur in useful forms. One may give the two eigenvalues
as in the paper, or simply give an integral determinant-one matrix with
trace greater than two. The trace criterion also produces concrete
examples without a spectral hypothesis.
-/

@[expose] public section
noncomputable section
namespace OneSided.Jordan
open Module

/-- The orthonormal frames for the stable and unstable Jordan blocks
use unit vectors on the two distinct eigenlines of A. -/
structure Spectrum (A : SL) where
  r : ℝ
  pos : 0 < r
  lt : r < 1
  v : Plane
  w : Plane
  norm_v : ‖v‖ = 1
  norm_w : ‖w‖ = 1
  stable : linear A v = r • v
  unstable : linear A w = r⁻¹ • w

variable (A : SL)

def trace : ℝ := (A.val 0 0 : ℝ) + (A.val 1 1 : ℝ)

theorem determinant :
    (A.val 0 0 : ℝ) * A.val 1 1 - (A.val 0 1 : ℝ) * A.val 1 0 = 1 := by
  have h := A.property
  rw [Matrix.det_fin_two] at h
  exact_mod_cast h

theorem eigenvector {r s : ℝ} (h : trace A = r+s) (hm : r*s = 1) (hne : r ≠ s) :
    ∃ x : Plane, x ≠ 0 ∧ linear A x = r • x := by
  have hp : r^2 - ((A.val 0 0 : ℝ) + A.val 1 1) * r + 1 = 0 := by
    change r^2 - trace A*r + 1 = 0
    rw [h]
    nlinarith


  by_cases hx : vec (A.val 0 1) (r-A.val 0 0) = 0
  · refine ⟨vec (r-A.val 1 1) (A.val 1 0),?_,?_⟩
    · intro hy
      have e₀ : r - (A.val 0 0 : ℝ) = 0 := congrArg (fun z : Plane => z 1) hx
      have e₁ : r - (A.val 1 1 : ℝ) = 0 := congrArg (fun z : Plane => z 0) hy
      unfold trace at h
      exact hne (by linarith)
    · apply plane_ext <;> simp [linear_apply] <;> nlinarith [determinant A]
  · refine ⟨_,hx,?_⟩
    apply plane_ext <;> simp [linear_apply] <;> nlinarith [determinant A]

theorem unit_eigenvector {r : ℝ} (h : ∃ x : Plane, x ≠ 0 ∧ linear A x = r • x) :
    ∃ x : Plane, ‖x‖ = 1 ∧ linear A x = r • x := by
  obtain ⟨x,hx,he⟩ := h
  refine ⟨‖x‖⁻¹ • x,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  · rw [map_smul,he,smul_comm]

def Spectrum.ofVectors {r : ℝ} (hr : 0 < r) (hl : r < 1)
    (hv : ∃ x : Plane, x ≠ 0 ∧ linear A x = r • x)
    (hw : ∃ x : Plane, x ≠ 0 ∧ linear A x = r⁻¹ • x) : Spectrum A :=
  ⟨r,hr,hl,(unit_eigenvector A hv).choose,(unit_eigenvector A hw).choose,
    (unit_eigenvector A hv).choose_spec.1,(unit_eigenvector A hw).choose_spec.1,
    (unit_eigenvector A hv).choose_spec.2,(unit_eigenvector A hw).choose_spec.2⟩

def Spectrum.ofEigenvalues {r : ℝ} (hr : 0 < r) (hl : r < 1)
    (hs : End.HasEigenvalue (realAction A) r)
    (hu : End.HasEigenvalue (realAction A) r⁻¹) : Spectrum A :=
  Spectrum.ofVectors A hr hl (by
    obtain ⟨x,hx,hx'⟩ := hs.exists_hasEigenvector
    exact ⟨x,hx',End.mem_eigenspace_iff.mp hx⟩) (by
    obtain ⟨x,hx,hx'⟩ := hu.exists_hasEigenvector
    exact ⟨x,hx',End.mem_eigenspace_iff.mp hx⟩)

def root (t : ℝ) : ℝ := (t - Real.sqrt (t^2 - 4)) / 2

theorem root_spec {t : ℝ} (ht : 2 < t) :
    0 < root t ∧ root t < 1 ∧ t = root t + (root t)⁻¹ := by
  let s := (t + Real.sqrt (t^2 - 4)) / 2
  have hs : 1 < s := by unfold s; linarith [Real.sqrt_nonneg (t^2 - 4)]
  have hs' : 0 < s := zero_lt_one.trans hs
  have hm : root t * s = 1 := by
    have he := Real.sq_sqrt (show 0 ≤ t^2-4 by nlinarith)
    unfold root s
    nlinarith
  have he : s = (root t)⁻¹ := eq_inv_of_mul_eq_one_right hm
  have hp : 0 < root t := pos_of_mul_pos_left (by rw [hm]; norm_num) hs'.le
  refine ⟨hp,(mul_lt_mul_iff_left₀ hs').mp (by rw [hm,one_mul]; exact hs),?_⟩
  rw [← he]
  unfold root s
  ring

def Spectrum.ofTrace (ht : 2 < trace A) : Spectrum A :=
  let h := root_spec ht
  let he := h.2.2
  let hm := mul_inv_cancel₀ h.1.ne'
  let hn := (h.2.1.trans (one_lt_inv₀ h.1 |>.mpr h.2.1)).ne
  Spectrum.ofVectors A h.1 h.2.1 (eigenvector A he hm hn)
    (eigenvector A (he.trans (add_comm _ _)) ((mul_comm _ _).trans hm) hn.symm)

namespace Spectrum

variable {A} (D : Spectrum A)

theorem v_ne : D.v ≠ 0 := norm_ne_zero_iff.mp (D.norm_v ▸ one_ne_zero)
theorem w_ne : D.w ≠ 0 := norm_ne_zero_iff.mp (D.norm_w ▸ one_ne_zero)

theorem split : IsCompl (axis D.v) (axis D.w) :=
  complementary (linear A) D.v_ne D.w_ne D.stable D.unstable
    (D.lt.trans (one_lt_inv₀ D.pos |>.mpr D.lt)).ne

theorem bounds :
    ∃ K q : ℝ, 0 < K ∧ 0 < q ∧ q < 1 ∧ ∀ n : ℕ,
      (∀ z ∈ axis D.v, ‖(lift (linear A) ^ n) z‖ ≤ K*q^n * ‖z‖) ∧
      (∀ z ∈ axis D.w, ‖z‖ ≤ K*q^n * ‖(lift (linear A) ^ n) z‖) :=
  estimates D.pos D.lt (linear A) D.stable D.unstable

end Spectrum

/-- A concrete matrix with characteristic polynomial X² - 3X + 1. -/
def cat : SL := Matrix.SpecialLinearGroup.mk !![(2:ℤ),1;1,1] (by
  norm_num [Matrix.det_fin_two])

theorem cat_trace : trace cat = 3 := by
  change ((2:ℤ) : ℝ) + ((1:ℤ) : ℝ) = 3
  norm_num

def catSpectrum : Spectrum cat := Spectrum.ofTrace cat (by rw [cat_trace]; norm_num)

theorem cat_rate : catSpectrum.r = (3 - Real.sqrt 5)/2 := by
  change root (trace cat) = _
  rw [cat_trace,root]
  norm_num

end OneSided.Jordan
