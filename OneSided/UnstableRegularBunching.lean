module

public import OneSided.BundleHolderProjector
public import OneSided.StableStretch

/-!
# The norm estimate for the invariant section

The contraction still holds after multiplication by the norm of the
full inverse derivative. Its stable summand occurs only through the
stable condition number.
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

private lemma scale_bound (A : X →L[ℝ] Y) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ x, a * ‖A x‖ ≤ b * ‖x‖) : a * ‖A‖ ≤ b := by
  rw [← Real.norm_of_nonneg ha,← norm_smul]
  refine ContinuousLinearMap.opNorm_le_bound _ hb fun x => ?_
  rw [smul_apply,norm_smul,Real.norm_of_nonneg ha]
  exact h x

lemma two_bound (A : X →L[ℝ] Y) (B : Y →L[ℝ] X) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x y, ‖A x‖ * ‖B y‖ ≤ c * ‖x‖ * ‖y‖) : ‖A‖ * ‖B‖ ≤ c := by
  rw [mul_comm]
  refine scale_bound A (norm_nonneg _) hc fun x => ?_
  rw [mul_comm]
  exact scale_bound B (norm_nonneg _) (by positivity) (h x)

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    {S U : Submodule ℝ X} {S' U' : Submodule ℝ Y}
    {C d R : ℝ}

structure Estimates (h : IsCompl S U) (k : IsCompl S' U') (D : X ≃L[ℝ] Y)
    (C d R : ℝ) : Prop where
  nonneg : 0 ≤ C
  decay : 0 ≤ d
  distortion : 0 ≤ R
  ps : ∀ x, ‖proj h x‖ ≤ C*‖x‖
  ps' : ∀ y, ‖proj k y‖ ≤ C*‖y‖
  pu' : ∀ y, ‖proj k.symm y‖ ≤ C*‖y‖
  stable : ∀ v ∈ S, D v ∈ S'
  unstable : ∀ v ∈ U, D v ∈ U'
  contract : ∀ v ∈ S, ‖D v‖ ≤ d*‖v‖
  expand : ∀ v ∈ U, ‖v‖ ≤ d*‖D v‖
  stretch : ∀ u ∈ S, ∀ v ∈ S, ‖D u‖ * ‖v‖ ≤ R * (‖u‖ * ‖D v‖)

namespace Estimates
variable {h : IsCompl S U} {k : IsCompl S' U'} {D : X ≃L[ℝ] Y}
    (H : Estimates h k D C d R)
include H

lemma symmS (y : Y) : D.symm (proj k y) ∈ S := by
  have he : D.symm (proj k y) = proj h (D.symm y) := by
    apply D.injective
    rw [D.apply_symm_apply]
    simpa only [ContinuousLinearEquiv.coe_coe,D.apply_symm_apply] using!
      (proj_natural h k D.toContinuousLinearMap H.stable H.unstable (D.symm y)).symm
  exact he.symm ▸ proj_mem h (D.symm y)

lemma symmU (y : Y) : D.symm (proj k.symm y) ∈ U := by
  have he : D.symm (proj k.symm y) = proj h.symm (D.symm y) := by
    apply D.injective
    rw [D.apply_symm_apply]
    simpa only [ContinuousLinearEquiv.coe_coe,D.apply_symm_apply] using!
      (proj_natural h.symm k.symm D.toContinuousLinearMap H.unstable H.stable (D.symm y)).symm
  exact he.symm ▸ proj_mem h.symm (D.symm y)

lemma intrinsic :
    ‖(proj k).comp D.toContinuousLinearMap‖ ≤ C*d ∧
    ‖D.symm.toContinuousLinearMap.comp (proj k.symm)‖ ≤ C*d ∧
    ‖(proj k).comp D.toContinuousLinearMap‖ * ‖D.symm.toContinuousLinearMap.comp (proj k)‖
      ≤ R*C^2 := by
  have hc := H.nonneg
  have hd := H.decay
  have hr := H.distortion
  refine ⟨ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun x => ?_),
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun y => ?_),
    two_bound _ _ (by positivity) (fun x y => ?_)⟩
  · rw [ContinuousLinearMap.comp_apply,
      ← proj_natural h k D.toContinuousLinearMap H.stable H.unstable,mul_comm C,mul_assoc]
    exact (H.contract _ (proj_mem h _)).trans (mul_le_mul_of_nonneg_left (H.ps x) hd)
  · have hb := H.expand _ (H.symmU y)
    rw [D.apply_symm_apply] at hb
    rw [mul_comm C,mul_assoc]
    exact hb.trans (mul_le_mul_of_nonneg_left (H.pu' y) hd)
  · rw [ContinuousLinearMap.comp_apply,
      ← proj_natural h k D.toContinuousLinearMap H.stable H.unstable]
    have hb := H.stretch _ (proj_mem h x) _ (H.symmS y)
    rw [D.apply_symm_apply] at hb
    exact hb.trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul (H.ps x) (H.ps' y) (norm_nonneg _) (by positivity)) hr).trans_eq (by ring))

end Estimates
end OneSided.UnstableRegular
