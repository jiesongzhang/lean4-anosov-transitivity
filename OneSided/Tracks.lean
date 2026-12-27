module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Short tracks from local boxes

The center path is parametrized by arclength. The transported path
need not be rectifiable. We only use plaque distances on subarcs and
contraction of these distances under each pullback. The intrinsic metric
space can change from one iterate to the next.
-/

@[expose] public section

namespace OneSided

/-- Vertices of a subdivision, followed through the m+j backward steps.
The first index of p is the pullback time and the second is the vertex. -/
def TrackChain (θ H A L : ℝ) (m j : ℕ) (w : ℝ) : Prop :=
  ∃ (n : ℕ) (Y : ℕ → Type) (metric : ∀ k, MetricSpace (Y k))
    (p : ∀ k, ℕ → Y k),
  letI := metric
  (n : ℝ) ≤ A * (1 + L) * H ^ m ∧
  w ≤ dist (p (m + j) 0) (p (m + j) n) ∧
  (∀ i < n, dist (p 0 i) (p 0 (i + 1)) ≤ A) ∧
  (∀ k < m + j, ∀ i < n, dist (p (k + 1) i) (p (k + 1) (i + 1)) ≤
    θ * dist (p k i) (p k (i + 1)))

namespace TrackChain

variable {θ H A L w : ℝ} {m j : ℕ}

/-- Sum the endpoint bounds after pullback. -/
theorem bound (h : TrackChain θ H A L m j w) (hθ : 0 < θ) (hA : 0 < A) :
    w ≤ A ^ 2 * (1 + L) * H ^ m * θ ^ (m + j) := by
  obtain ⟨n, Y, metric, p, hn, hw, hbox, hcontract⟩ := h
  let := metric
  have hpiece (k : ℕ) (hk : k ≤ m + j) (i : ℕ) (hi : i < n) :
      dist (p k i) (p k (i + 1)) ≤ A * θ ^ k := by
    induction k with
    | zero => simpa using hbox i hi
    | succ k ih =>
      have hp := ih (le_trans (Nat.le_succ k) hk)
      apply (hcontract k hk i hi).trans
      apply (mul_le_mul_of_nonneg_left hp hθ.le).trans
      rw [pow_succ]
      exact le_of_eq (by ring)
  let r (i : ℕ) := dist (p (m + j) 0) (p (m + j) i)
  have hsum (i : ℕ) (hi : i ≤ n) : r i ≤ (i : ℝ) * (A * θ ^ (m + j)) := by
    induction i with
    | zero => simp [r]
    | succ i ih =>
      have ht := dist_triangle (p (m + j) 0) (p (m + j) i) (p (m + j) (i + 1))
      rw [Nat.cast_succ, add_mul, one_mul]
      exact ht.trans (add_le_add (ih (le_trans (Nat.le_succ i) hi))
        (hpiece _ le_rfl i hi))
  calc
    w ≤ r n := hw
    _ ≤ (n : ℝ) * (A * θ ^ (m + j)) := hsum _ le_rfl
    _ ≤ A * (1 + L) * H ^ m * (A * θ ^ (m + j)) :=
      mul_le_mul_of_nonneg_right hn (by positivity)
    _ = _ := by ring

/-- Produce the subdivision for a prefix of arclength T, where L bounds
the full path length. Only center displacement is measured in arclength.
The local bound applies as soon as the iterated subarc fits in a box. -/
theorem of_arclength {T ξ : ℝ} (Y : ℕ → Type) [∀ k, MetricSpace (Y k)]
    (p : ∀ k, ℝ → Y k) (hH : 1 ≤ H) (hξ : 0 < ξ)
    (hA : 1 + 1 / ξ ≤ A) (hT : 0 ≤ T) (hL : T ≤ L)
    (hw : w ≤ dist (p (m + j) 0) (p (m + j) T))
    (hbox : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → (t - s) * H ^ m ≤ ξ →
      dist (p 0 s) (p 0 t) ≤ A)
    (hcontract : ∀ k < m + j, ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
      (t - s) * H ^ m ≤ ξ →
      dist (p (k + 1) s) (p (k + 1) t) ≤ θ * dist (p k s) (p k t)) :
    TrackChain θ H A L m j w := by
  have hH' : 1 ≤ H ^ m := one_le_pow₀ hH
  have hpH := zero_lt_one.trans_le hH
  have hL' := hT.trans hL
  let n := ⌊T * H ^ m / ξ⌋₊ + 1
  have hn : 0 < (n : ℝ) := by unfold n; positivity
  have hcount : (n : ℝ) ≤ A * (1 + L) * H ^ m := by
    have h₁ : 1 ≤ (1 + L) * H ^ m :=
      one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hL') hH'
    have h₂ := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hL.trans (le_add_of_nonneg_left zero_le_one))
        (pow_nonneg hpH.le m)) hξ.le
    calc
      (n : ℝ) ≤ T * H ^ m / ξ + 1 := by
        unfold n
        rw [Nat.cast_add, Nat.cast_one]
        exact add_le_add (Nat.floor_le (by positivity)) le_rfl
      _ ≤ (1 + L) * H ^ m / ξ + (1 + L) * H ^ m := add_le_add h₂ h₁
      _ = (1 + 1 / ξ) * (1 + L) * H ^ m := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hA (by positivity)) (by positivity)
  let x (i : ℕ) := (i : ℝ) * (T / n)
  have hend : x n = T := mul_div_cancel₀ _ hn.ne'
  have hmono : Monotone x := fun _ _ h =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (div_nonneg hT hn.le)
  have hstep (i : ℕ) : (x (i + 1) - x i) * H ^ m ≤ ξ := by
    have hlt : T * H ^ m / ξ < (n : ℝ) := by
      unfold n
      rw [Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    have hdiff : x (i + 1) - x i = T / n := by
      unfold x
      rw [Nat.cast_add, Nat.cast_one]
      ring
    rw [hdiff, div_mul_eq_mul_div, div_le_iff₀ hn, mul_comm ξ]
    exact ((div_lt_iff₀ hξ).mp hlt).le
  have hx : x 0 = 0 := by simp [x]
  refine ⟨n, Y, inferInstance, fun k i => p k (x i), hcount, ?_, ?_, ?_⟩
  · change w ≤ dist (p (m + j) (x 0)) (p (m + j) (x n))
    rwa [hx, hend]
  · intro i hi
    exact hbox _ _ (hx.ge.trans (hmono (Nat.zero_le _))) (hmono (Nat.le_succ i))
      ((hmono hi).trans hend.le) (hstep i)
  · intro k hk i hi
    exact hcontract k hk _ _ (hx.ge.trans (hmono (Nat.zero_le _))) (hmono (Nat.le_succ i))
      ((hmono hi).trans hend.le) (hstep i)

end TrackChain

end OneSided
