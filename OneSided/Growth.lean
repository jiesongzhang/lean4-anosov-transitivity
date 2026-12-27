module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Removing the backward time from a diameter estimate

The time needed to make tracks short can depend logarithmically on the
unknown maximal displacement. The proof uses a separate small exponential
majorant for each requested power of the path length. Its constant is
uniform in both the path length and the displacement.
-/

@[expose] public section

open Real Filter Set
open scoped Topology

namespace OneSided

/-- An upper bound of arbitrarily small exponential rate, valid at all times. -/
def Subexp (D : ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ A : ℝ, ∀ j : ℕ, log (D j) ≤ A + δ * (j : ℝ)

/-- Passage from a limit at infinity to a uniform logarithmic envelope. -/
theorem Subexp.of_tendsto_zero {D : ℕ → ℝ}
    (h : Tendsto (fun j : ℕ => log (D j) / (j : ℝ)) atTop (𝓝 0)) :
    Subexp D := by
  intro δ hδ
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((h.eventually_lt_const hδ).and (eventually_gt_atTop 0))
  obtain ⟨A, hA⟩ := ((Set.finite_Iio N).image (fun i => log (D i))).bddAbove
  refine ⟨max A 0, fun j => ?_⟩
  rcases lt_or_ge j N with hj | hj
  · exact ((hA (Set.mem_image_of_mem _ hj)).trans (le_max_left _ _)).trans
      (le_add_of_nonneg_right (by positivity))
  · obtain ⟨hle, hp⟩ := hN j hj
    exact ((div_lt_iff₀ (Nat.cast_pos.mpr hp)).mp hle).le.trans
      (le_add_of_nonneg_left (le_max_right _ _))

/-- A running maximum of distortion at times up to the current time
retains the original growth bound. -/
theorem Subexp.envelope {D E : ℕ → ℝ} (hs : Subexp D)
    (he : ∀ j : ℕ, ∃ i ≤ j, E j = D i) : Subexp E := by
  intro δ hδ
  obtain ⟨A, hA⟩ := hs δ hδ
  refine ⟨A, fun j => ?_⟩
  obtain ⟨i, hij, hi⟩ := he j
  rw [hi]
  exact (hA i).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr hij) hδ.le))

private theorem log_linear (δ : ℝ) (hδ : 0 < δ) (j : ℕ) :
    log (1 + (j : ℝ)) ≤ (δ - 1 - log δ) + δ * (j : ℝ) := by
  have h : 0 < 1 + (j : ℝ) := by positivity
  have h' := log_le_sub_one_of_pos (mul_pos hδ h)
  rw [log_mul hδ.ne' h.ne'] at h'
  linarith only [h']

/-- The polynomial in the backward time and the fixed power of the
distortion can be absorbed together in an arbitrarily small exponential. -/
theorem log_slide_bound {D : ℕ → ℝ} (hD : ∀ j, 1 ≤ D j) (hs : Subexp D)
    (d : ℕ) {C : ℝ} (hC : 0 ≤ C) {σ : ℝ} (hσ : 0 < σ) :
    ∃ B : ℝ, ∀ j : ℕ,
      log (1 + C * (1 + (j : ℝ)) ^ (d + 1) * (D j) ^ (2 * d)) ≤
        B + σ * (j : ℝ) := by
  let p := d + 1
  let q := 2 * d
  have hpq : 0 < (p : ℝ) + (q : ℝ) := by unfold p q; positivity
  let δ := σ / ((p : ℝ) + (q : ℝ))
  have hδ := div_pos hσ hpq
  have hrate : ((p : ℝ) + (q : ℝ)) * δ = σ := mul_div_cancel₀ _ hpq.ne'
  obtain ⟨A, hA⟩ := hs δ hδ
  refine ⟨log (1 + C) + p * (δ - 1 - log δ) + q * A, fun j => ?_⟩
  have hu : 1 ≤ 1 + (j : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg j)
  have hv : 0 < D j := zero_lt_one.trans_le (hD j)
  have hl : 1 ≤ (1 + (j : ℝ)) ^ p * (D j) ^ q :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hu) (one_le_pow₀ (hD j))
  calc
    _ ≤ log ((1 + C) * (1 + (j : ℝ)) ^ p * (D j) ^ q) := by
      apply log_le_log (by positivity)
      change 1 + C * _ ^ p * _ ^ q ≤ _
      linarith only [hl]
    _ = log (1 + C) + p * log (1 + (j : ℝ)) + q * log (D j) := by
      rw [log_mul (by positivity) (by positivity),
        log_mul (by positivity) (by positivity), log_pow, log_pow]
    _ ≤ log (1 + C) + p * ((δ - 1 - log δ) + δ * (j : ℝ)) +
          q * (A + δ * (j : ℝ)) :=
      add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (log_linear δ hδ j) (Nat.cast_nonneg p)))
        (mul_le_mul_of_nonneg_left (hA j) (Nat.cast_nonneg q))
    _ = _ := by rw [← hrate]; ring

private theorem small_rate (b c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ σ : ℝ, 0 < σ ∧ σ * b ≤ ε / 2 ∧ σ * c ≤ 1 / 2 := by
  let σ := min (ε / 2 / (|b| + 1)) (1 / 2 / (|c| + 1))
  have hp : 0 < σ := by unfold σ; positivity
  refine ⟨σ, hp, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left
      ((le_abs_self b).trans (le_add_of_nonneg_right zero_le_one)) hp.le).trans
      ((le_div_iff₀ (by positivity : 0 < |b| + 1)).mp (min_le_left _ _))
  · exact (mul_le_mul_of_nonneg_left
      ((le_abs_self c).trans (le_add_of_nonneg_right zero_le_one)) hp.le).trans
      ((le_div_iff₀ (by positivity : 0 < |c| + 1)).mp (min_le_right _ _))

/-- Proposition 6.1, quantitative part. The constant is chosen before the
length, radius and backward time. There is no smallness requirement on
the coefficient of the logarithm of the unknown radius. -/
theorem growth_bound {D : ℕ → ℝ} (hD : ∀ j, 1 ≤ D j) (hs : Subexp D)
    (d : ℕ) {C a b c : ℝ} (hC : 0 ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (L X : ℝ) (j : ℕ), 0 ≤ L → 1 ≤ X →
      (j : ℝ) ≤ a + b * log (1 + L) + c * log X →
      X ≤ 1 + C * (1 + (j : ℝ)) ^ (d + 1) * (D j) ^ (2 * d) →
      X ≤ K * (1 + L) ^ ε := by
  obtain ⟨σ, hσ, hb, hc⟩ := small_rate b c hε
  obtain ⟨B, hB⟩ := log_slide_bound hD hs d hC hσ
  refine ⟨exp (2 * (B + σ * a)), exp_pos _, ?_⟩
  intro L X j hL hX hj hslide
  have hpX := zero_lt_one.trans_le hX
  have hlogX := (log_le_log hpX hslide).trans (hB j)
  have hlength := log_nonneg (le_add_of_nonneg_right hL : 1 ≤ 1 + L)
  rw [rpow_def_of_pos (by positivity : 0 < 1 + L), ← exp_add, ← log_le_iff_le_exp hpX]
  linarith only [hlogX, mul_le_mul_of_nonneg_left hj hσ.le,
    mul_le_mul_of_nonneg_right hb hlength, mul_le_mul_of_nonneg_right hc (log_nonneg hX)]

/-- Take a strict upper integer approximation on the scale q. -/
private theorem discrete_time {q x : ℝ} (hq : 0 < q) (hx : 0 ≤ x) :
    ∃ n : ℕ, x < (n : ℝ) * q ∧ (n : ℝ) ≤ (x + q) / q := by
  refine ⟨⌊x / q⌋₊ + 1, ?_, ?_⟩
  · rw [Nat.cast_add, Nat.cast_one, ← div_lt_iff₀ hq]
    exact Nat.lt_floor_add_one _
  · rw [Nat.cast_add, Nat.cast_one, add_div, div_self hq.ne']
    exact add_le_add (Nat.floor_le (div_nonneg hx hq.le)) le_rfl

/-- First contract the stable radii into one box, then pull back until
the bound on unstable tracks is strictly smaller than the target scale.
The constants do not depend on the disk, the path, or the prefix. -/
theorem short_track_times {θ H ξ η C : ℝ} (hθ : 0 < θ) (hθ' : θ < 1)
    (hH : 1 ≤ H) (hξ : 0 < ξ) (hη : 0 < η) (hC : 0 < C) :
    ∃ a b c : ℝ, ∀ L X : ℝ, 0 ≤ L → 1 ≤ X →
      ∃ m j : ℕ, θ ^ m * X ≤ ξ ∧ C * (1 + L) * H ^ m * θ ^ (m + j) < η ∧
        (j : ℝ) ≤ a + b * log (1 + L) + c * log X := by
  let q := -log θ
  let u := |log ξ|
  let v := |log C| + |log η|
  have hq : 0 < q := neg_pos.mpr (log_neg hθ hθ')
  have hlogH := log_nonneg hH
  have hpH := zero_lt_one.trans_le hH
  refine ⟨(v + (u + q) / q * log H + q) / q, 1 / q, log H / q / q, ?_⟩
  intro L X hL hX
  have hpX := zero_lt_one.trans_le hX
  have hpL : 0 < 1 + L := by positivity
  have hL' : 0 ≤ log (1 + L) := log_nonneg (le_add_of_nonneg_right hL)
  obtain ⟨m, hm, hm'⟩ := discrete_time hq
    (add_nonneg (abs_nonneg (log ξ)) (log_nonneg hX))
  obtain ⟨j, hj, hj'⟩ := discrete_time hq
    (show 0 ≤ v + log (1 + L) + (m : ℝ) * log H by unfold v; positivity)
  refine ⟨m, j, ?_, ?_, ?_⟩
  · apply (log_le_log_iff (by positivity) hξ).mp
    rw [log_mul (by positivity) hpX.ne', log_pow]
    unfold q at hm
    linarith only [hm, neg_le_abs (log ξ)]
  · apply (log_lt_log_iff (by positivity) hη).mp
    rw [log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_mul hC.ne' hpL.ne',
      log_pow, log_pow, Nat.cast_add]
    have hθm := mul_nonpos_of_nonneg_of_nonpos
      (Nat.cast_nonneg m : (0 : ℝ) ≤ m) (log_neg hθ hθ').le
    unfold q v at hj
    linarith only [hj, hθm, le_abs_self (log C), neg_le_abs (log η)]
  · calc
      (j : ℝ) ≤ (v + log (1 + L) + (m : ℝ) * log H + q) / q := hj'
      _ ≤ (v + log (1 + L) + ((u + log X + q) / q) * log H + q) / q :=
        div_le_div_of_nonneg_right
          (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hm' hlogH)) le_rfl) hq.le
      _ = _ := by ring

/-- The original envelope sampled at multiples of N controls all
segments for the iterated system. -/
theorem Subexp.iterate {D : ℕ → ℝ} (hs : Subexp D) (N : ℕ) : Subexp (fun j => D (N * j)) := by
  intro δ hδ
  obtain ⟨A, hA⟩ := hs (δ / ((N : ℝ) + 1)) (by positivity)
  refine ⟨A, fun j => (hA (N * j)).trans ?_⟩
  rw [Nat.cast_mul, ← mul_assoc]
  have hdiv : δ / ((N : ℝ) + 1) * N ≤ δ := by
    apply (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (by positivity : 0 ≤ δ / ((N : ℝ) + 1))).trans
    rw [div_mul_cancel₀ _ (by positivity)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg _))

end OneSided
