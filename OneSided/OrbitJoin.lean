module

public import OneSided.OrbitLimits

/-!
# Reversal and concatenation of contracting paths

A single proportional change of parameter gives the speed estimate at
every forward time. Zero length is handled before dividing by a speed.
-/

@[expose] public section

open Metric Function Set unitInterval

namespace OneSided

variable {M : Type} [MetricSpace M] {g : M ≃ₜ M} {θ a b : ℝ} {x y z : M}

/-- Reverse a path without changing any of the speed bounds. -/
theorem Reach.symm (h : Reach g θ a x y) : Reach g θ a y x := by
  obtain ⟨c, hx, hy, hc⟩ := h
  refine ⟨fun s => c (σ s), by simpa, by simpa, ?_⟩
  intro n s t
  have he : dist (σ s) (σ t) = dist s t := by
    rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq,
      coe_symm_eq, coe_symm_eq, sub_sub_sub_cancel_left, abs_sub_comm]
  exact (hc n (σ s) (σ t)).trans_eq (by rw [he])

private theorem zero_endpoints (h : Reach g θ 0 x y) : x = y := by
  obtain ⟨c, hx, hy, hc⟩ := h
  apply dist_le_zero.mp
  simpa [hx, hy] using hc 0 0 1

private theorem ordered_speed {c : I → M} (h : OrbitPath g θ a x y c)
    (ha : 0 < a) (n : ℕ) (s t : I) (hst : a * (s : ℝ) ≤ a * (t : ℝ)) :
    dist (g^[n] (c s)) (g^[n] (c t)) ≤ θ ^ n * (a * (t : ℝ) - a * (s : ℝ)) := by
  apply (h.2.2 n s t).trans_eq
  rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg
    (sub_nonneg.mpr ((mul_le_mul_iff_right₀ ha).mp hst)), mul_assoc, mul_sub]

private theorem join_pos (h : Reach g θ a x y) (k : Reach g θ b y z)
    (ha : 0 < a) (hb : 0 < b) : Reach g θ (a+b) x z := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨d, hd⟩ := k
  let T (s : I) : ℝ := (a+b) * s
  have hT : Monotone T := fun _ _ h => mul_le_mul_of_nonneg_left h (by positivity)
  have h0 : T 0 = 0 := by simp [T]
  have h1 : T 1 = a + b := by simp [T]
  let l (s : I) (hs : T s ≤ a) : I :=
    ⟨T s / a, div_nonneg (h0 ▸ hT (show (0 : I) ≤ s from s.2.1)) ha.le,
      (div_le_one ha).mpr hs⟩
  let r (s : I) (hs : a < T s) : I :=
    ⟨(T s - a) / b, div_nonneg (sub_nonneg.mpr hs.le) hb.le,
      (div_le_one hb).mpr (by
        have := hT (show s ≤ (1 : I) from s.2.2)
        linarith only [this, h1])⟩
  have hl (s : I) (hs : T s ≤ a) : a * ↑(l s hs) = T s := mul_div_cancel₀ _ ha.ne'
  have hr (s : I) (hs : a < T s) : b * ↑(r s hs) = T s - a := mul_div_cancel₀ _ hb.ne'
  let f (s : I) := if hs : T s ≤ a then c (l s hs) else d (r s (lt_of_not_ge hs))
  have speed (n : ℕ) (s t : I) (hst : s ≤ t) :
      dist (g^[n] (f s)) (g^[n] (f t)) ≤ θ ^ n * (a+b) * dist s t := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (show (s : ℝ) ≤ t from hst)), mul_assoc, mul_sub]
    change _ ≤ θ ^ n * (T t - T s)
    have hst' := hT hst
    by_cases ht : T t ≤ a
    · have hs := hst'.trans ht
      simp only [f, dite_eq_left hs, dite_eq_left ht]
      apply (ordered_speed hc ha n (l s hs) (l t ht) (by
        rw [hl s hs, hl t ht]
        exact hst')).trans_eq
      rw [hl s hs, hl t ht]
    · have ht' := lt_of_not_ge ht
      by_cases hs : T s ≤ a
      · simp only [f, dite_eq_left hs, dite_eq_right ht]
        have left := ordered_speed hc ha n (l s hs) 1 (by
          simpa only [hl s hs, show ((1 : I) : ℝ) = 1 by rfl, mul_one])
        have right := ordered_speed hd hb n 0 (r t ht') (by
          rw [hr t ht', show ((0 : I) : ℝ) = 0 by rfl, mul_zero]
          exact sub_nonneg.mpr ht'.le)
        rw [hl s hs, show ((1 : I) : ℝ) = 1 by rfl, mul_one, hc.2.1] at left
        rw [hr t ht', show ((0 : I) : ℝ) = 0 by rfl, mul_zero, hd.1] at right
        exact (dist_triangle _ _ _).trans ((add_le_add left right).trans_eq (by ring))
      · simp only [f, dite_eq_right hs, dite_eq_right ht]
        apply (ordered_speed hd hb n (r s (lt_of_not_ge hs)) (r t ht') (by
          rw [hr s (lt_of_not_ge hs), hr t ht']
          exact sub_le_sub_right hst' a)).trans_eq
        rw [hr s (lt_of_not_ge hs), hr t ht', sub_sub_sub_cancel_right]
  refine ⟨f, ?_, ?_, ?_⟩
  · have hs : T 0 ≤ a := h0.trans_le ha.le
    have he : l 0 hs = 0 := Subtype.ext (by simp [l, h0])
    simpa only [f, dite_eq_left hs, he] using hc.1
  · have hs : ¬ T 1 ≤ a := by linarith only [h1, hb]
    have he : r 1 (lt_of_not_ge hs) = 1 := Subtype.ext (by simp [r, h1, hb.ne'])
    simpa only [f, dite_eq_right hs, he] using hd.2.1
  · intro n s t
    rcases le_total s t with hst | hts
    · exact speed n s t hst
    · rw [dist_comm, dist_comm s t]
      exact speed n t s hts

/-- Concatenate the two paths in proportion to their initial speed bounds. -/
theorem Reach.join (h : Reach g θ a x y) (k : Reach g θ b y z)
    (_hθ : 0 ≤ θ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Reach g θ (a+b) x z := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [zero_add, zero_endpoints h]
    exact k
  rcases hb.eq_or_lt with rfl | hb
  · rw [add_zero, ← zero_endpoints k]
    exact h
  exact join_pos h k ha hb

end OneSided
