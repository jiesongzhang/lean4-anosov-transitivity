module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Dyadic summation along a stable segment

Parametrize by remaining length normalized to the interval [0, 1]. An
oscillation bound is available on intervals whose length is a controlled
fraction of the left endpoint. The argument uses a finite subdivision
only, with no continuity hypothesis on the function being bounded.
-/

@[expose] public section

namespace OneSided

/-- On each interval [t, 2t] use the same number of equal subdivisions. -/
private theorem one_shell {u : ℝ → ℝ} {t Q E : ℝ}
    (ht : 0 < t) (hQ : 0 < Q) (hE : 0 ≤ E)
    (hosc : ∀ x y : ℝ, t ≤ x → x ≤ y → y ≤ 2 * t →
      (y - x) * Q ≤ x → u y ≤ u x + E) :
    u (2 * t) ≤ u t + (Q + 1) * E := by
  let m := ⌊Q⌋₊ + 1
  have hmq : Q < m := by
    unfold m
    rw [Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have hmq' : (m : ℝ) ≤ Q + 1 := by
    unfold m
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add (Nat.floor_le hQ.le) le_rfl
  have hm : 0 < (m : ℝ) := hQ.trans hmq
  let δ := t / m
  have hδ : 0 < δ := div_pos ht hm
  have hprod : (m : ℝ) * δ = t := mul_div_cancel₀ _ hm.ne'
  let x (i : ℕ) := t + (i : ℝ) * δ
  have hlast : x m = 2 * t := by unfold x; rw [hprod, two_mul]
  have hinc {i k : ℕ} (hik : i ≤ k) : x i ≤ x k :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hik) hδ.le)
  have hstep (i : ℕ) : x (i + 1) - x i = δ := by
    unfold x
    rw [Nat.cast_add, Nat.cast_one]
    ring
  have hsum (i : ℕ) (hi : i ≤ m) : u (x i) ≤ u t + (i : ℝ) * E := by
    induction i with
    | zero => simp [x]
    | succ i ih =>
      have hti : t ≤ x i := le_add_of_nonneg_right
        (mul_nonneg (Nat.cast_nonneg i) hδ.le)
      have hsmall : (x (i + 1) - x i) * Q ≤ x i := by
        rw [hstep, mul_comm]
        exact (mul_le_mul_of_nonneg_right hmq.le hδ.le).trans (hprod.le.trans hti)
      have hlocal := hosc _ _ hti (hinc (Nat.le_succ i))
        ((hinc hi).trans hlast.le) hsmall
      rw [Nat.cast_succ]
      linarith only [hlocal, ih (le_trans (Nat.le_succ i) hi)]
  rw [← hlast]
  exact (hsum m le_rfl).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hmq' hE))

/-- A tail estimate and the local bounds on the remaining shells
control the endpoint with a loss linear in the number of shells. -/
theorem dyadic_bound {u : ℝ → ℝ} {D C E : ℝ} {n : ℕ}
    (hD : 1 ≤ D) (hC : 1 ≤ C) (hE : 0 ≤ E)
    (htail : u (1 / (2 : ℝ) ^ n) ≤ E)
    (hosc : ∀ t s : ℝ, 1 / (2 : ℝ) ^ n ≤ t → t ≤ s → s ≤ 1 →
      (s - t) * (C * D ^ 2) ≤ t → u s ≤ u t + E) :
    u 1 ≤ (1 + (n : ℝ) * (C + 1) * D ^ 2) * E := by
  let r (i : ℕ) := 1 / (2 : ℝ) ^ i
  have hzero : r 0 = 1 := by simp [r]
  have hanti {i k : ℕ} (hik : i ≤ k) : r k ≤ r i :=
    div_le_div_of_nonneg_left zero_le_one (by positivity)
      (pow_le_pow_right₀ (by norm_num) hik)
  have hdouble (i : ℕ) : 2 * r (i + 1) = r i := by
    unfold r
    rw [pow_succ, ← div_div, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have hQ : 0 < C * D ^ 2 :=
    mul_pos (zero_lt_one.trans_le hC) (pow_pos (zero_lt_one.trans_le hD) _)
  have hsum (i : ℕ) (hi : i ≤ n) :
      u 1 ≤ u (r i) + (i : ℝ) * (C * D ^ 2 + 1) * E := by
    induction i with
    | zero => simp [hzero]
    | succ i ih =>
      have hstep : u (2 * r (i + 1)) ≤ u (r (i + 1)) + (C * D ^ 2 + 1) * E := by
        apply one_shell (by unfold r; positivity) hQ hE
        intro x y hx hxy hy hsmall
        rw [hdouble] at hy
        exact hosc x y ((hanti hi).trans hx) hxy
          (hy.trans ((hanti (Nat.zero_le i)).trans hzero.le)) hsmall
      rw [hdouble] at hstep
      rw [Nat.cast_succ]
      linarith only [hstep, ih (le_trans (Nat.le_succ i) hi)]
  have hcost : C * D ^ 2 + 1 ≤ (C + 1) * D ^ 2 := by
    rw [add_mul, one_mul]
    exact add_le_add le_rfl (one_le_pow₀ hD)
  linarith only [htail, hsum n le_rfl, mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg n)) hE]

/-- With b(j+1) shells the extra powers are one in (1+j) and two
in the distortion, exactly those in Proposition 5.1. -/
theorem dyadic_poly {B C : ℝ} (hB : 0 ≤ B) (hC : 1 ≤ C) (b d : ℕ)
    (hd : 1 ≤ d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (j : ℕ) (D : ℝ), 1 ≤ D →
      (1 + ((b * (j + 1) : ℕ) : ℝ) * (C + 1) * D ^ 2) *
        (B * (1 + (j : ℝ)) ^ d * D ^ (2 * (d - 1))) ≤
          K * (1 + (j : ℝ)) ^ (d + 1) * D ^ (2 * d) := by
  have hC' : 0 ≤ C := zero_le_one.trans hC
  refine ⟨(1 + (b : ℝ) * (C + 1)) * B, by positivity, fun j D hD => ?_⟩
  have hD' := zero_lt_one.trans_le hD
  have hbase : 1 ≤ (1 + (j : ℝ)) * D ^ 2 :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (Nat.cast_nonneg _))
      (one_le_pow₀ hD)
  have hpow : D ^ (2 * d) = D ^ (2 * (d - 1)) * D ^ 2 := by
    conv_lhs => rw [show 2 * d = 2 * (d - 1) + 2 by omega, pow_add]
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ, hpow]
  calc
    _ ≤ ((1 + (j : ℝ)) * D ^ 2 + b * ((j : ℝ) + 1) * (C + 1) * D ^ 2) *
          (B * (1 + (j : ℝ)) ^ d * D ^ (2 * (d - 1))) :=
      mul_le_mul_of_nonneg_right (add_le_add hbase le_rfl) (by positivity)
    _ = _ := by ring

end OneSided
