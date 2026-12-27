module

public import OneSided.Gelfand

/-!
# A finite cone test for a positive periodic distortion rate

Conjugation acts on the space of bounded real endomorphisms. A nonzero
direction that expands uniformly under its iterates forces exponential
growth of the condition numbers. Along a finite orbit segment the heights
used to measure expansion can vary from step to step.
-/

@[expose] public section

namespace OneSided

open Function Filter Real

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Conjugation by an invertible bounded linear map. -/
def Ad (A : E ≃L[ℝ] E) (X : E →L[ℝ] E) : E →L[ℝ] E :=
  A.toContinuousLinearMap.comp (X.comp A.symm.toContinuousLinearMap)

theorem Ad_trans (A B : E ≃L[ℝ] E) (X : E →L[ℝ] E) :
    Ad (A.trans B) X = Ad B (Ad A X) := rfl

theorem norm_Ad_le (A : E ≃L[ℝ] E) (X : E →L[ℝ] E) :
    ‖Ad A X‖ ≤ distortion A * ‖X‖ := by
  apply (A.toContinuousLinearMap.opNorm_comp_le (X.comp A.symm.toContinuousLinearMap)).trans
  apply (mul_le_mul_of_nonneg_left (X.opNorm_comp_le A.symm.toContinuousLinearMap)
    (norm_nonneg A.toContinuousLinearMap)).trans
  unfold distortion
  exact le_of_eq (by ring)

/-- An invariant set of nonzero operators with a uniform expansion factor
for conjugation. Convexity and closure under scalars are unnecessary. -/
def ExpandingCone (A : E ≃L[ℝ] E) : Prop :=
  ∃ (K : Set (E →L[ℝ] E)) (r : ℝ), K.Nonempty ∧ 0 ∉ K ∧ 1 < r ∧
    ∀ X ∈ K, Ad A X ∈ K ∧ r * ‖X‖ ≤ ‖Ad A X‖

/-- Along the segment starting at `p`, step `i` maps cone `i` into cone
`i + 1` and expands its height by at least `r i`. Individual factors may
be smaller than one. The endpoint comparisons convert the product into an
expansion estimate for the ordinary operator norm. -/
def ConeChain (g : M → M) (F : M → E ≃L[ℝ] E) (p : M) (k : ℕ) : Prop :=
  ∃ (K : ℕ → Set (E →L[ℝ] E)) (w : ℕ → (E →L[ℝ] E) → ℝ) (r : ℕ → ℝ),
    (K 0).Nonempty ∧ 0 ∉ K 0 ∧ K k ⊆ K 0 ∧
    (∀ X ∈ K 0, ‖X‖ ≤ w 0 X) ∧ (∀ X ∈ K k, w k X ≤ ‖X‖) ∧
    1 < ∏ i ∈ Finset.range k, r i ∧
    ∀ i < k, 0 ≤ r i ∧ ∀ X ∈ K i,
      Ad (F (g^[i] p)) X ∈ K (i + 1) ∧
      r i * w i X ≤ w (i + 1) (Ad (F (g^[i] p)) X)

variable {g : M → M} {F : M → E ≃L[ℝ] E} {p : M} {k : ℕ}

/-- Multiplying the one-step estimates gives a cone for the whole segment. -/
theorem ConeChain.expandingCone (h : ConeChain g F p k) :
    ExpandingCone (segment g F k p) := by
  obtain ⟨K, w, r, hne, hz, hclose, hstart, hend, hprod, hstep⟩ := h
  refine ⟨K 0, ∏ i ∈ Finset.range k, r i, hne, hz, hprod, ?_⟩
  intro X hX
  have along (n : ℕ) (hn : n ≤ k) :
      Ad (segment g F n p) X ∈ K n ∧
      (∏ i ∈ Finset.range n, r i) * ‖X‖ ≤ w n (Ad (segment g F n p) X) := by
    induction n with
    | zero =>
      rw [Finset.prod_range_zero, one_mul]
      exact ⟨hX, hstart X hX⟩
    | succ n ih =>
      obtain ⟨hm, hl⟩ := ih (Nat.le_of_succ_le hn)
      obtain ⟨hr, hmap⟩ := hstep n hn
      obtain ⟨hm', hl'⟩ := hmap _ hm
      rw [segment, Ad_trans, Finset.prod_range_succ, mul_comm _ (r n), mul_assoc]
      exact ⟨hm', (mul_le_mul_of_nonneg_left hl hr).trans hl'⟩
  obtain ⟨hm, hl⟩ := along k le_rfl
  exact ⟨hclose hm, hl.trans (hend _ hm)⟩

/-- A single expanding cone at a periodic return yields an exponential
lower bound for distortion at every multiple of the period. -/
theorem ExpandingCone.return_growth (hc : ExpandingCone (segment g F k p))
    (hp : IsPeriodicPt g k p) :
    ∃ r : ℝ, 1 < r ∧ ∀ n : ℕ, r ^ n ≤ distortion (segment g F (k * n) p) := by
  obtain ⟨K, r, ⟨X, hX⟩, hz, hr, hstep⟩ := hc
  have hx : 0 < ‖X‖ := norm_pos_iff.mpr (fun he => hz (he ▸ hX))
  have along (n : ℕ) :
      Ad (segment g F (k * n) p) X ∈ K ∧
      r ^ n * ‖X‖ ≤ ‖Ad (segment g F (k * n) p) X‖ := by
    induction n with
    | zero =>
      rw [Nat.mul_zero, pow_zero, one_mul]
      exact ⟨hX, le_rfl⟩
    | succ n ih =>
      obtain ⟨hm, hl⟩ := hstep _ ih.1
      rw [Nat.mul_succ, segment_add, show g^[k * n] p = p from hp.mul_const n,
        Ad_trans, pow_succ', mul_assoc]
      exact ⟨hm, (mul_le_mul_of_nonneg_left ih.2 (zero_le_one.trans hr.le)).trans hl⟩
  refine ⟨r, hr, fun n => ?_⟩
  exact le_of_mul_le_mul_right ((along n).2.trans (norm_Ad_le _ _)) hx

namespace Cocycle

variable [MetricSpace M] [Nontrivial E] (C : Cocycle g E)

/-- Taking logs in a growth estimate gives a quantitative lower bound on
the difference of the two real return rates. -/
theorem return_gap_lower (hp : IsPeriodicPt g k p) {r : ℝ} (hr : 0 < r)
    (hg : ∀ n : ℕ, r ^ n ≤ distortion (segment g C.step (k * n) p)) :
    log r / k ≤ C.upperRate p k - C.lowerRate p k := by
  apply ge_of_tendsto (C.return_formula p k hp)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hl := log_le_log (pow_pos hr n) (hg n)
  rw [log_pow, mul_comm] at hl
  rw [Nat.cast_mul, ← mul_div_mul_right (log r) (k : ℝ) hn'.ne']
  exact div_le_div_of_nonneg_right hl (by positivity)

/-- A finite expanding cone at a periodic return detects a strictly positive
gap without any approximation of the numerical value of either exponent. -/
theorem ExpandingCone_positive (hk : 0 < k) (hp : IsPeriodicPt g k p)
    (hc : ExpandingCone (segment g C.step k p)) :
    0 < C.upperRate p k - C.lowerRate p k := by
  obtain ⟨r, hr, hg⟩ := hc.return_growth hp
  exact (div_pos (log_pos hr) (Nat.cast_pos.mpr hk)).trans_le
    (C.return_gap_lower hp (zero_lt_one.trans hr) hg)

end Cocycle

end OneSided
