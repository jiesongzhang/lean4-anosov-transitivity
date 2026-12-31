module

public import OneSided.UnstableRegularBunching

/-!
# Uniform control in a compact system of coordinates
-/

@[expose] public section
noncomputable section
open Function Filter Set Topology
open scoped ContDiff
namespace OneSided.UnstableRegular

open BundleHolder
variable {X Y W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {L C d R : ℝ}

lemma scalar_bound {u v w e : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (h : w ≤ e + v) (hu' : u ≤ C*d) (hv' : v ≤ C*d)
    (he : u*e ≤ R*C^2) :
    u * v * (w+1) ≤ (R*C^2 + C*d*(C*d+1)) * (C*d) := by
  have hc := hu.trans hu'
  have hh : u*(w+1) ≤ R*C^2 + C*d*(C*d+1) := by
    calc
      _ ≤ u*(e+v+1) := by gcongr
      _ = u*e + u*(v+1) := by ring
      _ ≤ _ := add_le_add he (by gcongr)
  rw [mul_right_comm]
  exact mul_le_mul hh hv' hv (le_trans (by positivity) hh)

lemma three_norm (A : W →L[ℝ] X) (B : X →L[ℝ] Y) (D : Y →L[ℝ] W)
    (hA : ‖A‖ ≤ L) (hD : ‖D‖ ≤ L) :
    ‖D.comp (B.comp A)‖ ≤ L^2 * ‖B‖ := by
  have hl := (norm_nonneg _).trans hA
  calc
    _ ≤ ‖D‖ * (‖B‖ * ‖A‖) := (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ L * (‖B‖ * L) := by gcongr
    _ = _ := by ring

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    {S U : Submodule ℝ X} {S' U' : Submodule ℝ Y}
    {h : IsCompl S U} {k : IsCompl S' U'} {D : X ≃L[ℝ] Y}

theorem Estimates.coordinates (H : Estimates h k D C d R)
    (rx : X →L[ℝ] W) (wx : W →L[ℝ] X) (ry : Y →L[ℝ] W) (wy : W →L[ℝ] Y)
    (h₁ : ∀ v, wy (ry v) = v)
    (hrx : ‖rx‖ ≤ L) (hwx : ‖wx‖ ≤ L) (hry : ‖ry‖ ≤ L) (hwy : ‖wy‖ ≤ L) :
    let A := ry.comp (D.toContinuousLinearMap.comp wx)
    let B := rx.comp (D.symm.toContinuousLinearMap.comp wy)
    let Q := coord k.symm ry wy
    ‖(1-Q)*A‖ * ‖B*Q‖ * (‖B‖+1) ≤
      (R*(L^2*C)^2 + L^2*C*d*(L^2*C*d+1)) * (L^2*C*d) := by
  intro A B Q
  have e₁ : (1-Q)*A = ry.comp (((proj k).comp D.toContinuousLinearMap).comp wx) := by
    ext v
    change ry (D (wx v)) - ry (proj k.symm (wy (ry (D (wx v))))) = ry (proj k (D (wx v)))
    rw [h₁,proj_sub k,map_sub]
  have e₂ : B*Q = rx.comp ((D.symm.toContinuousLinearMap.comp (proj k.symm)).comp wy) := by
    ext v
    change rx (D.symm (wy (ry (proj k.symm (wy v))))) = rx (D.symm (proj k.symm (wy v)))
    rw [h₁]
  have e₃ : B*(1-Q) = rx.comp ((D.symm.toContinuousLinearMap.comp (proj k)).comp wy) := by
    ext v
    change rx (D.symm (wy (v - ry (proj k.symm (wy v))))) = rx (D.symm (proj k (wy v)))
    rw [map_sub,h₁,proj_sub k]
  obtain ⟨ha,hb,hc⟩ := H.intrinsic
  have hA := three_norm wx ((proj k).comp D.toContinuousLinearMap) ry hwx hry
  have hB := three_norm wy (D.symm.toContinuousLinearMap.comp (proj k.symm)) rx hwy hrx
  have hE := three_norm wy (D.symm.toContinuousLinearMap.comp (proj k)) rx hwy hrx
  rw [← e₁] at hA
  rw [← e₂] at hB
  rw [← e₃] at hE
  apply scalar_bound (e := ‖B*(1-Q)‖) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
  · simpa only [← mul_add,sub_add_cancel,mul_one] using norm_add_le (B*(1-Q)) (B*Q)
  · rw [mul_assoc]
    exact hA.trans (mul_le_mul_of_nonneg_left ha (sq_nonneg _))
  · rw [mul_assoc]
    exact hB.trans (mul_le_mul_of_nonneg_left hb (sq_nonneg _))
  · apply (mul_le_mul hA hE (norm_nonneg _) (by positivity)).trans
    rw [mul_mul_mul_comm]
    exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq (by ring)

end OneSided.UnstableRegular
