module

public import OneSided.CyclicTracing
public import Mathlib.Data.Finset.Max

/-!
# Exponential closing with a coefficient linear in the return error

Start from a periodic tracing point at a fixed coarse scale. Apply the
three-time inequality at a maximum of the tracking error, using the inverse
Lipschitz bound at the jump. This bounds the entire segment by a constant
times the return error. Removing one point from both ends at a time then
gives geometric decay with the original contraction factor.
-/

@[expose] public section

open Function
namespace OneSided.LocalHyperbolicity

variable {M : Type} [MetricSpace M] {g : M ≃ₜ M} (D : LocalHyperbolicity g)
  {x p : M} {n : ℕ}

private theorem interior_step {i : ℕ}
    (h : dist (g^[i+1] x) (g^[i+1] p) ≤ D.δ) :
    dist (g^[i+1] x) (g^[i+1] p) ≤ D.θ *
      max (dist (g^[i] x) (g^[i] p)) (dist (g^[i+2] x) (g^[i+2] p)) := by
  simpa only [iterate_succ_apply', g.symm_apply_apply] using D.cone _ _ h

/-- Each step inward improves the uniform bound by a factor of `θ`.
This finite-segment estimate does not require a local product. -/
theorem segment_decay {B : ℝ}
    (h : ∀ i ≤ n, dist (g^[i] x) (g^[i] p) ≤ D.δ)
    (hb : ∀ i ≤ n, dist (g^[i] x) (g^[i] p) ≤ B) (i : ℕ) (hi : i ≤ n) :
    dist (g^[i] x) (g^[i] p) ≤ B * D.θ ^ min i (n-i) := by
  suffices ∀ k j : ℕ, k ≤ j → j + k ≤ n →
      dist (g^[j] x) (g^[j] p) ≤ B * D.θ ^ k by
    exact this _ i (min_le_left _ _) (by omega)
  intro k
  induction k with
  | zero =>
    intro j _ hj
    rw [pow_zero, mul_one]
    exact hb j hj
  | succ k ih =>
    rintro (_ | j) h₁ h₂
    · omega
    apply (D.interior_step (h (j+1) (by omega))).trans
    rw [pow_succ, ← mul_assoc, mul_comm _ D.θ]
    exact mul_le_mul_of_nonneg_left
      (max_le (ih j (by omega) (by omega)) (ih (j+2) (by omega) (by omega))) D.pos.le

/-- If `p` is already a coarse periodic tracer, its actual error is
controlled by the jump, with no use of a shadowing modulus. -/
theorem periodic_segment_bound {H : ℝ} (hH : 0 ≤ H)
    (hinv : ∀ u v, dist (g.symm u) (g.symm v) ≤ H * dist u v)
    (hn : 0 < n) (hp : IsPeriodicPt g n p)
    (h : ∀ i ≤ n, dist (g^[i] x) (g^[i] p) ≤ D.δ) :
    ∀ i ≤ n, dist (g^[i] x) (g^[i] p) ≤
      (1 + D.θ * H) / (1 - D.θ) * dist (g^[n] x) x := by
  let a (i : ℕ) := dist (g^[i] x) (g^[i] p)
  let d := dist (g^[n] x) x
  have hd : 0 ≤ d := dist_nonneg
  have hex : (Finset.range (n+1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image _ a hex
  have hm' : m ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  have hb (i : ℕ) (hi : i ≤ n) : a i ≤ a m :=
    hmax i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  have hprev : dist (g.symm x) (g.symm p) ≤ a m + H * d := by
    have h₁ : dist (g.symm (g^[n] x)) (g.symm p) ≤ a m := by
      have he (y : M) : g.symm (g^[n] y) = g^[n-1] y := by
        cases n with
        | zero => omega
        | succ n => rw [iterate_succ_apply', g.symm_apply_apply, Nat.add_sub_cancel]
      have he' : g.symm p = g^[n-1] p := by simpa only [hp.eq] using he p
      rw [he, he']
      exact hb _ (Nat.sub_le n 1)
    rw [dist_comm]
    exact (dist_triangle _ (g.symm (g^[n] x)) _).trans
      (add_le_add ((dist_comm _ _).le.trans h₁) (hinv _ _))
  have hstep (i : ℕ) (hi : i < n) : a i ≤ D.θ * (a m + H * d) := by
    have he : a m ≤ a m + H * d := le_add_of_nonneg_right (mul_nonneg hH hd)
    cases i with
    | zero =>
      apply (D.cone x p (h 0 (Nat.zero_le n))).trans
      exact mul_le_mul_of_nonneg_left (max_le hprev ((hb 1 hn).trans he)) D.pos.le
    | succ i =>
      apply (D.interior_step (h _ hi.le)).trans
      exact mul_le_mul_of_nonneg_left
        ((max_le (hb i (by omega)) (hb (i+2) hi)).trans he) D.pos.le
  have htop : a m ≤ D.θ * (a m + H * d) + d := by
    rcases hm'.lt_or_eq with hlt | he
    · exact (hstep m hlt).trans (le_add_of_nonneg_right hd)
    · have hend : a n ≤ a 0 + d := by
        unfold a d
        rw [hp.eq, add_comm]
        exact dist_triangle _ x _
      exact (congrArg a he).le.trans (hend.trans (add_le_add (hstep 0 hn) le_rfl))
  intro i hi
  apply (hb i hi).trans
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr D.lt)]
  change a m * (1 - D.θ) ≤ (1 + D.θ * H) * d
  linarith only [htop]

variable [CompactSpace M]

/-- The constants are uniform in both the point and the return time. -/
theorem linear_closing (hc : CyclicShadowing g) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ n : ℕ, 0 < n → ∀ x, dist (g^[n] x) x < δ →
      ∃ p, IsPeriodicPt g n p ∧ ∀ i ≤ n, dist (g^[i] x) (g^[i] p) ≤
        C * dist (g^[n] x) x * D.θ ^ min i (n-i) := by
  obtain ⟨H,hH,_,hinv⟩ := D.global_bound
  obtain ⟨δ,hδ,hclose⟩ := hc.closing D.δ D.radius_pos
  have hH' := zero_le_one.trans hH
  refine ⟨(1 + D.θ * H) / (1 - D.θ), δ, div_pos
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg D.pos.le hH')) (sub_pos.mpr D.lt), hδ, ?_⟩
  intro n hn x hx
  obtain ⟨p,hp,hnear⟩ := hclose n hn x hx
  have h (i) (hi : i ≤ n) := (hnear i hi).le
  exact ⟨p,hp,D.segment_decay h (D.periodic_segment_bound hH' hinv hn hp h)⟩

/-- Two-sided shadowing supplies the cyclic tracing used to start the estimate. -/
theorem linear_closing_of_shadowing (hs : Dynamics.HasTwoSidedShadowing g) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ n : ℕ, 0 < n → ∀ x, dist (g^[n] x) x < δ →
      ∃ p, IsPeriodicPt g n p ∧ ∀ i ≤ n, dist (g^[i] x) (g^[i] p) ≤
        C * dist (g^[n] x) x * D.θ ^ min i (n-i) :=
  D.linear_closing (cyclicShadowing_of_topologicalAnosov ⟨⟨_, D.forward.expansive⟩, hs⟩)

end OneSided.LocalHyperbolicity
