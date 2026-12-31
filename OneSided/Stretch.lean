module

public import OneSided.Equation11
public import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition

/-!
# Equation (1.1) as a comparison of vector lengths

The two vectors live at the same point and travel for the same number
of steps. Writing the length ratios by cross multiplication includes
zero vectors without division. The argument uses the least upper bound
property of the operator norm and needs no choice of maximizing vectors.
-/

@[expose] public section

open Filter Real
namespace OneSided

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem norm_mul_bound (A : E →L[ℝ] E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ u, a * ‖A u‖ ≤ b * ‖u‖) : a * ‖A‖ ≤ b := by
  rw [← Real.norm_of_nonneg ha,← norm_smul]
  refine ContinuousLinearMap.opNorm_le_bound _ hb fun u => ?_
  rw [smul_apply,norm_smul,Real.norm_of_nonneg ha]
  exact h u

/-- The least common stretch-ratio bound is the condition number.
Only forward images of vectors occur on the right. -/
theorem distortion_le_iff_stretch (T : E ≃L[ℝ] E) {K : ℝ} (hK : 0 ≤ K) :
    distortion T ≤ K ↔ ∀ u v : E, ‖T u‖ * ‖v‖ ≤ K * (‖u‖ * ‖T v‖) := by
  constructor
  · intro h u v
    have hv := T.symm.toContinuousLinearMap.le_opNorm (T v)
    rw [ContinuousLinearEquiv.coe_coe,T.symm_apply_apply] at hv
    calc
      _ ≤ (‖T.toContinuousLinearMap‖ * ‖u‖) *
          (‖T.symm.toContinuousLinearMap‖ * ‖T v‖) :=
        mul_le_mul (T.toContinuousLinearMap.le_opNorm u) hv (norm_nonneg _) (by positivity)
      _ = distortion T * (‖u‖ * ‖T v‖) := mul_mul_mul_comm _ _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)
  · intro h
    refine norm_mul_bound T.symm.toContinuousLinearMap (norm_nonneg _) hK fun v => ?_
    rw [mul_comm]
    refine norm_mul_bound T.toContinuousLinearMap (norm_nonneg _) (by positivity) fun u => ?_
    have hu := h u (T.symm v)
    rw [T.apply_symm_apply] at hu
    rw [mul_comm,mul_right_comm K, mul_assoc]
    exact hu

/-- Every invertible endomorphism of a real line has distortion one,
in any norm on the line. -/
theorem distortion_eq_one_of_finrank_one (T : E ≃L[ℝ] E) (hd : Module.finrank ℝ E = 1) :
    distortion T = 1 := by
  obtain ⟨x,hx,hs⟩ := finrank_eq_one_iff'.mp hd
  let : Nontrivial E := ⟨x,0,hx⟩
  refine le_antisymm ((distortion_le_iff_stretch T zero_le_one).mpr ?_) (distortion_ge_one _)
  intro u v
  obtain ⟨a,rfl⟩ := hs u
  obtain ⟨b,rfl⟩ := hs v
  simp only [map_smul,norm_smul,one_mul]
  exact le_of_eq (by ring)

namespace Cocycle

variable {M : Type} [MetricSpace M] [CompactSpace M] [Nonempty M] {g : M → M}
  (C : Cocycle g E)

theorem equation11_of_finrank_one (hd : Module.finrank ℝ E = 1) : C.Equation11 := by
  obtain ⟨x,hx,_⟩ := finrank_eq_one_iff'.mp hd
  let : Nontrivial E := ⟨x,0,hx⟩
  exact C.equation11_of_bounded (A := 1) fun _ _ => (distortion_eq_one_of_finrank_one _ hd).le

variable [Nontrivial E]

/-- Original time scale, with no envelope, inverse matrix or operator
norm in the criterion. Both test vectors start in the same fiber. -/
theorem equation11_iff_stretch :
    C.Equation11 ↔ ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ x : M, ∀ u v : E,
      ‖segment g C.step n x u‖ * ‖v‖ ≤
        exp (ε * n) * (‖u‖ * ‖segment g C.step n x v‖) := by
  constructor
  · intro h ε he
    filter_upwards [h.eventually_lt_const he,eventually_gt_atTop 0] with n hn hp
    have hu := (div_lt_iff₀ (Nat.cast_pos.mpr hp)).mp hn
    have hk := (log_lt_iff_lt_exp (zero_lt_one.trans_le (C.Ks_lower n))).mp hu
    exact fun x => (distortion_le_iff_stretch _ (exp_pos _).le).mp ((C.le_Ks n x).trans hk.le)
  · intro h
    apply C.equation11_iff_good_lengths.mpr
    intro ε he
    obtain ⟨n,hp,hn⟩ := ((eventually_gt_atTop 0).and (h (ε/2) (half_pos he))).exists
    obtain ⟨x,hx⟩ := C.Ks_attained n
    have hd := (distortion_le_iff_stretch _ (exp_pos _).le).mpr (hn x)
    rw [← hx] at hd
    exact ⟨n,hp,((log_le_iff_le_exp (zero_lt_one.trans_le (C.Ks_lower n))).mpr hd).trans_lt
      (mul_lt_mul_of_pos_right (half_lt_self he) (Nat.cast_pos.mpr hp))⟩

end Cocycle
end OneSided
