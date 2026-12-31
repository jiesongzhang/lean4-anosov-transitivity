module

public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Quantitative separation of the stable and unstable bundles

Complementarity alone has no quantitative content. A contracting and
expanding estimate for the same derivative, together with an upper
bound for its norm, gives uniform bounds for both projections.
-/

@[expose] public section
noncomputable section
open Submodule
namespace OneSided.BundleHolder

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {S U : Submodule ℝ X} {S' U' : Submodule ℝ Y}

def proj (h : IsCompl S U) : X →L[ℝ] X :=
  (S.projection U h).toContinuousLinearMap

theorem proj_mem (h : IsCompl S U) (v : X) : proj h v ∈ S :=
  projection_apply_mem h v

theorem proj_self (h : IsCompl S U) {v : X} (hv : v ∈ S) :
    proj h v = v :=
  projection_apply_of_mem_left h hv

theorem proj_zero (h : IsCompl S U) {v : X} (hv : v ∈ U) :
    proj h v = 0 :=
  projection_apply_of_mem_right h hv

theorem proj_add (h : IsCompl S U) (v : X) :
    proj h v + proj h.symm v = v :=
  projection_add_projection_eq_self h v

theorem proj_sub (h : IsCompl S U) (v : X) :
    proj h v = v - proj h.symm v :=
  eq_sub_iff_add_eq.mpr (proj_add h v)

theorem proj_natural [FiniteDimensional ℝ Y]
    (h : IsCompl S U) (h' : IsCompl S' U') (D : X →L[ℝ] Y)
    (hs : ∀ v ∈ S, D v ∈ S') (hu : ∀ v ∈ U, D v ∈ U') (v : X) :
    D (proj h v) = proj h' (D v) := by
  conv_rhs => rw [← proj_add h v, map_add, map_add, proj_self h' (hs _ (proj_mem h _)),
    proj_zero h' (hu _ (proj_mem h.symm _)),add_zero]

theorem proj_defect [FiniteDimensional ℝ Y]
    (h : IsCompl S U) (h' : IsCompl S' U') (J : X →L[ℝ] Y) (v : X) :
    proj h' (J v) - J (proj h v) =
      proj h' (J (proj h.symm v)) - proj h'.symm (J (proj h v)) := by
  rw [proj_sub h'.symm,proj_sub h.symm, map_sub, map_sub]
  abel

theorem proj_bound {D : X →L[ℝ] Y} {q L : ℝ} (h : IsCompl S U)
    (hq : 0 ≤ q) (h₁ : q < 1) (hL : ‖D‖ ≤ L)
    (hs : ∀ v ∈ S, ‖D v‖ ≤ q * ‖v‖)
    (hu : ∀ v ∈ U, ‖v‖ ≤ q * ‖D v‖) (v : X) :
    ‖proj h.symm v‖ ≤ (q * (L+q) / (1-q*q)) * ‖v‖ := by
  have hd : 0 < 1-q*q := sub_pos.mpr ((mul_le_of_le_one_right hq h₁.le).trans_lt h₁)
  have hs' : ‖proj h v‖ ≤ ‖v‖ + ‖proj h.symm v‖ := by
    rw [proj_sub h]
    apply norm_sub_le
  have hu' : ‖D (proj h.symm v)‖ ≤ L*‖v‖ + q*(‖v‖ + ‖proj h.symm v‖) := by
    calc
      _ = ‖D v - D (proj h v)‖ := by rw [proj_sub h.symm,map_sub]
      _ ≤ ‖D v‖ + ‖D (proj h v)‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add ((D.le_opNorm _).trans (by gcongr))
        ((hs _ (proj_mem h _)).trans (by gcongr))
  have hh := (hu _ (proj_mem h.symm v)).trans (mul_le_mul_of_nonneg_left hu' hq)
  rw [div_mul_eq_mul_div,le_div_iff₀ hd]
  linarith

end OneSided.BundleHolder

