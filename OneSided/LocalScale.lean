module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Choice of radii and local scales

The singular value estimates introduce the same Jacobian factor in
two radius comparisons. Eliminating this factor costs two powers of
distortion. One choice of dyadic depth then makes the last interval
short and the logarithmic loss on the other intervals at most linear.
-/

@[expose] public section

namespace OneSided

open Real

/-- In the application J denotes the geometric mean of the singular values. -/
theorem source_scale {A δ : ℝ} (hA : 0 < A) (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 / 4 ∧ ∀ t D J : ℝ,
      0 ≤ t → 1 ≤ D → t ≤ A * D * J → c * t / D ^ 2 ≤ δ * J / D := by
  refine ⟨min (1 / 4) (δ / A), by positivity, min_le_left _ _, ?_⟩
  intro t D J ht hD hJ
  have hpD := zero_lt_one.trans_le hD
  have hprod : min (1 / 4) (δ / A) * t ≤ δ * J * D := by
    calc
      _ ≤ δ / A * t := mul_le_mul_of_nonneg_right (min_le_right _ _) ht
      _ ≤ δ / A * (A * D * J) := mul_le_mul_of_nonneg_left hJ (div_pos hδ hA).le
      _ = δ * J * D := by
        rw [← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ hA.ne']
        ring
  rw [div_le_div_iff₀ (by positivity) hpD]
  linarith only [mul_le_mul_of_nonneg_right hprod hpD.le]

/-- A single fixed base controls every final segment, including at time zero. -/
private theorem tail_depth {H c₀ : ℝ} (hH : 1 ≤ H) (hc₀ : 0 < c₀) :
    ∃ b : ℕ, ∀ j : ℕ, 1 / (2 : ℝ) ^ (b * (j + 1)) ≤ c₀ / H ^ j := by
  obtain ⟨n, _, hn⟩ := exists_nat_pow_near
    (hH.trans (le_max_left H (1 / c₀))) (by norm_num : (1 : ℝ) < 2)
  have hh := (le_max_left _ _).trans hn.le
  have hc : 1 ≤ c₀ * (2 : ℝ) ^ (n + 1) := by
    rw [mul_comm]
    exact (div_le_iff₀ hc₀).mp ((le_max_right _ _).trans hn.le)
  have hpH := zero_lt_one.trans_le hH
  refine ⟨n + 1, fun j => ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity), pow_mul, pow_succ', ← mul_assoc]
  exact mul_le_mul hc (pow_le_pow_left₀ hpH.le hh j) (by positivity) (by positivity)

/-- The raw inverse derivative estimate has a logarithm growing at most
linearly because the source scale is never below the dyadic cutoff.
Here W bounds D and T is the reciprocal of that cutoff. -/
private theorem inverse_loss {A c W T D t : ℝ} (hA : 0 < A) (hc : 0 < c)
    (hD : 1 ≤ D) (hDW : D ≤ W) (hT : 1 ≤ T) (ht : 1 / T ≤ t) :
    2 + A * W / (c * t / D ^ 2) ≤ (2 + A / c) * W ^ 3 * T := by
  have hpD := zero_lt_one.trans_le hD
  have hpW := hpD.trans_le hDW
  have hpT := zero_lt_one.trans_le hT
  have hpt := (div_pos zero_lt_one hpT).trans_le ht
  have hsq : D ^ 2 ≤ W ^ 2 * (t * T) := by
    have h₁ := pow_le_pow_left₀ hpD.le hDW 2
    have h₂ := (div_le_iff₀ hpT).mp ht
    simpa only [mul_one] using mul_le_mul h₁ h₂ zero_le_one (sq_nonneg W)
  have hpart : A * W / (c * t / D ^ 2) ≤ A / c * W ^ 3 * T := by
    rw [div_div_eq_mul_div, div_le_iff₀ (by positivity)]
    calc
      _ ≤ A * W * (W ^ 2 * (t * T)) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = A / c * W ^ 3 * T * (c * t) := by
        calc
          _ = (A / c * c) * W ^ 3 * T * t := by rw [div_mul_cancel₀ _ hc.ne']; ring
          _ = _ := by ring
  have hbig : 1 ≤ W ^ 3 * T :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (hD.trans hDW)) hT
  linarith only [hpart, hbig]

/-- Uniform constants for the short tail and the oscillation estimates
on all larger dyadic scales. -/
theorem local_scales {H A c c₀ : ℝ} (hH : 1 ≤ H) (hA : 0 < A)
    (hc : 0 < c) (hc₀ : 0 < c₀) :
    ∃ (b : ℕ) (B : ℝ), 1 ≤ B ∧ ∀ j : ℕ,
      1 / (2 : ℝ) ^ (b * (j + 1)) ≤ c₀ / H ^ j ∧
      ∀ D t : ℝ, 1 ≤ D → D ≤ H ^ (2 * j) → 1 / (2 : ℝ) ^ (b * (j + 1)) ≤ t →
        1 + log (2 + A * H ^ (2 * j) / (c * t / D ^ 2)) ≤ B * (1 + (j : ℝ)) := by
  obtain ⟨b, hb⟩ := tail_depth hH hc₀
  have hlogH := log_nonneg hH
  have hlogA : 0 ≤ log (2 + A / c) :=
    log_nonneg (by linarith only [(div_pos hA hc)])
  have hlog₂ : 0 ≤ log 2 := log_nonneg (by norm_num)
  have hpH := zero_lt_one.trans_le hH
  refine ⟨b, 1 + log (2 + A / c) + 6 * log H + b * log 2, ?_, fun j => ⟨hb j, ?_⟩⟩
  · linarith only [hlogA, hlogH, mul_nonneg (Nat.cast_nonneg b) hlog₂]
  intro D t hD hDW ht
  have hT : 1 ≤ (2 : ℝ) ^ (b * (j + 1)) := one_le_pow₀ (by norm_num)
  have hpt : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hpD := zero_lt_one.trans_le hD
  have hl := log_le_log (by positivity) (inverse_loss hA hc hD hDW hT ht)
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow] at hl
  push_cast at hl
  linarith only [hl, hlogH, Nat.cast_nonneg (α := ℝ) j,
    mul_nonneg hlogA (Nat.cast_nonneg j)]

end OneSided
