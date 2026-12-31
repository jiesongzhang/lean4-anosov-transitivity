module

public import OneSided.JordanRestriction
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Uniform hyperbolicity

A common exponential rate strictly between r and one absorbs the linear
factor in the norms of the stable iterate and the unstable inverse iterate.
The original Euclidean metric is used on both invariant planes.
-/

@[expose] public section
noncomputable section
namespace OneSided.Jordan
open Function Filter Topology

variable {r : ℝ} (hr : 0 < r) (h : r < 1)

include hr h in
theorem absorb :
    ∃ K q : ℝ, 0 < K ∧ 0 < q ∧ q < 1 ∧ ∀ n : ℕ, r^n * (1+(n:ℝ)/r) ≤ K*q^n := by
  obtain ⟨q,hrq,hq⟩ := exists_between h
  have hq' := hr.trans hrq
  have hu := (div_lt_one hq').mpr hrq
  have hu' := (div_pos hr hq').le
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hu' hu).add
    ((tendsto_self_mul_const_pow_of_lt_one hu' hu).div_const r)
  obtain ⟨b,hb⟩ := ht.bddAbove_range
  refine ⟨max b 1,q,lt_of_lt_of_le zero_lt_one (le_max_right _ _),hq',hq,fun n => ?_⟩
  rw [← div_le_iff₀ (pow_pos hq' n)]
  have hn : (r/q)^n + (n:ℝ) * (r/q)^n / r ≤ b := hb (Set.mem_range_self n)
  refine le_trans ?_ (hn.trans (le_max_left _ _))
  rw [div_pow]
  exact le_of_eq (by ring)

include h in
theorem block_bounds :
    ∃ K q : ℝ, 0 < K ∧ 0 < q ∧ q < 1 ∧ ∀ n : ℕ,
      ‖(power hr n).toContinuousLinearMap‖ ≤ K*q^n ∧
      ‖(power (inv_pos.mpr hr) n).symm.toContinuousLinearMap‖ ≤ K*q^n := by
  obtain ⟨K,q,hK,hq,hq',hk⟩ := absorb hr h
  refine ⟨K,q,hK,hq,hq',fun n => ⟨?_,?_⟩⟩
  · refine le_trans (block_upper _ _) ?_
    rw [abs_of_nonneg (show 0 ≤ (n:ℝ)/r by positivity)]
    exact hk n
  · rw [power,block_inv]
    refine le_trans (block_upper _ _) ?_
    rw [abs_neg,abs_of_nonneg (show 0 ≤ (n:ℝ)/r⁻¹ by positivity),inv_pow,inv_inv]
    refine le_trans ?_ (hk n)
    have ht : r ≤ r⁻¹ := h.le.trans (one_le_inv₀ hr |>.mpr h.le)
    gcongr

variable (C : Plane ≃L[ℝ] Plane) {v w : Plane}

include hr h in
theorem estimates (hv : C v = r • v) (hw : C w = r⁻¹ • w) :
    ∃ K q : ℝ, 0 < K ∧ 0 < q ∧ q < 1 ∧ ∀ n : ℕ,
      (∀ z ∈ axis v, ‖(lift C ^ n) z‖ ≤ K*q^n * ‖z‖) ∧
      (∀ z ∈ axis w, ‖z‖ ≤ K*q^n * ‖(lift C ^ n) z‖) := by
  obtain ⟨K,q,hK,hq,hq',hk⟩ := block_bounds hr h
  refine ⟨K,q,hK,hq,hq',fun n => ⟨?_,?_⟩⟩
  · rintro _ ⟨x,rfl⟩
    rw [lift_pow,invariant_iterate C hr hv,frame_norm,frame_norm,mul_left_comm (K*q^n)]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact ((power hr n).toContinuousLinearMap.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (hk n).1 (norm_nonneg _))
  · rintro _ ⟨x,rfl⟩
    rw [lift_pow,invariant_iterate C (inv_pos.mpr hr) hw,frame_norm,frame_norm,
      mul_left_comm (K*q^n)]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    let A := power (inv_pos.mpr hr) n
    have b : ‖A.symm (A x)‖ ≤ K*q^n * ‖A x‖ :=
      (A.symm.toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hk n).2 (norm_nonneg _))
    rwa [A.symm_apply_apply] at b

end OneSided.Jordan
