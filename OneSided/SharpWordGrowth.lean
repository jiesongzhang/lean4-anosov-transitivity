module

public import OneSided.LatticeGrowth
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-!
# Sharp word-ball estimates in every finite generating set

Each letter of the lattice cube can be written as a uniformly bounded
word in the given alphabet. This changes only the growth constants.
-/

@[expose] public section
open Set
open scoped Pointwise
namespace OneSided

variable {G : Type*} [Group G] {S T : Set G}

theorem wordBall_finite (hS : S.Finite) (n : ℕ) : (wordBall S n).Finite := by
  induction n with
  | zero =>
    rw [wordBall,pow_zero]
    exact Set.finite_singleton _
  | succ n ih =>
    rw [wordBall,pow_succ]
    exact ih.mul ((hS.union hS.inv).insert 1)

theorem wordBall_exhaust (hg : Subgroup.closure S = ⊤) (x : G) :
    ∃ m : ℕ, x ∈ wordBall S m := by
  have h : x ∈ Subgroup.closure S := by rw [hg]; trivial
  induction h using Subgroup.closure_induction_right with
  | one => exact ⟨0, by rw [wordBall,pow_zero]; exact Set.mem_one.mpr rfl⟩
  | mul_right x _ y hy ih =>
    obtain ⟨n,hn⟩ := ih
    refine ⟨n+1, ?_⟩
    rw [wordBall,pow_succ]
    exact Set.mul_mem_mul hn (Set.mem_insert_of_mem _ (Or.inl hy))
  | mul_inv_cancel x _ y hy ih =>
    obtain ⟨n,hn⟩ := ih
    refine ⟨n+1, ?_⟩
    rw [wordBall,pow_succ]
    exact Set.mul_mem_mul hn (Set.mem_insert_of_mem _ (Or.inr (by simpa using hy)))

theorem wordBall_rescale (hg : Subgroup.closure S = ⊤) (hT : T.Finite) :
    ∃ m : ℕ, 0 < m ∧ ∀ n, wordBall T (n / m) ⊆ wordBall S n := by
  choose len hlen using wordBall_exhaust hg
  obtain ⟨m,hm⟩ := (((hT.union hT.inv).insert 1).image len).bddAbove
  have h : insert 1 (T ∪ T⁻¹) ⊆ wordBall S (m+1) := by
    intro x hx
    exact Set.pow_subset_pow_right (Set.mem_insert 1 (S ∪ S⁻¹))
      ((hm (Set.mem_image_of_mem len hx)).trans (Nat.le_succ m)) (hlen x)
  refine ⟨m+1,Nat.succ_pos _,fun n ↦ ?_⟩
  refine (Set.pow_subset_pow_left (n := n / (m+1)) h).trans ?_
  rw [wordBall,← pow_mul]
  exact Set.pow_subset_pow_right (Set.mem_insert 1 (S ∪ S⁻¹)) (Nat.mul_div_le n _)

namespace LatticeGrowth

variable {d : ℕ} {N : Subgroup G} (e : N ≃* Multiplicative (Fin d → ℤ))

include e

theorem lower_all (hg : Subgroup.closure S = ⊤) (hS : S.Finite) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c * (1 + (n : ℝ))^d ≤ ((wordBall S n).ncard : ℝ) := by
  obtain ⟨T,hT,ht⟩ := lower e
  obtain ⟨m,hm,hs⟩ := wordBall_rescale hg hT
  refine ⟨((m : ℝ)^d)⁻¹,by positivity,fun n ↦ ?_⟩
  have he := (ht (n / m) (wordBall_finite hT _)).trans (Set.ncard_le_ncard (hs n)
    (wordBall_finite hS n))
  have hb : 1 + (n : ℝ) ≤ (m : ℝ) * (((n / m : ℕ) : ℝ) + 1) := by
    rw [add_comm]
    exact_mod_cast (show n+1 ≤ m * (n / m + 1) from Nat.lt_mul_div_succ n hm)
  rw [inv_mul_le_iff₀ (by positivity : 0 < (m : ℝ)^d)]
  refine (pow_le_pow_left₀ (by positivity) hb d).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast he) (by positivity)

theorem sharp [N.Normal] [N.FiniteIndex] (hg : Subgroup.closure S = ⊤) (hS : S.Finite) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, (wordBall S n).Finite ∧
      c * (1 + (n : ℝ))^d ≤ ((wordBall S n).ncard : ℝ) ∧
      ((wordBall S n).ncard : ℝ) ≤ C * (1 + (n : ℝ))^d := by
  have : Group.FG G := Group.fg_iff.mpr ⟨S,hg,hS⟩
  obtain ⟨c,hc,hl⟩ := lower_all e hg hS
  obtain ⟨C,hC,hu⟩ := (upper e).2 S hS
  exact ⟨c,C,hc,hC,fun n ↦ ⟨(hu n).1,hl n,(hu n).2⟩⟩

end LatticeGrowth
end OneSided
