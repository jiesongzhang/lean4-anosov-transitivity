module

public import OneSided.GroupInputs
import Gromov.FormalConjecturesCheck

/-!
# The polynomial growth theorem in the word metric used by the deck action

The use of Aaron Hill's proof is private to this file. The conclusion is in
the language of the dynamics library. Polynomial growth is measured in
symmetric balls with the identity adjoined, so no new generating set or
change of polynomial degree is needed.
-/

public section

open scoped Pointwise
open FormalConjecturesCheck

namespace OneSided

private theorem wordBall_eq_CayleyBall {Γ : Type*} [Group Γ] (S : Set Γ) (hS : S.Finite)
    (n : ℕ) : wordBall S n = CayleyBall S n := by
  classical
  rw [← coe_normGen_pow S hS n, Finset.coe_pow, wordBall]
  have h : (normGen S hS : Set Γ) = insert 1 (S ∪ S⁻¹) := by
    ext g
    simp [mem_normGen]
  rw [h]

/-- Gromov's forward implication, with the exponent and generating sets
used in the fundamental group estimates of this development. -/
theorem PolynomialGrowth.virtuallyNilpotent {Γ : Type*} [Group Γ] {d : ℕ}
    (h : PolynomialGrowth Γ d) : Group.IsVirtuallyNilpotent Γ := by
  obtain ⟨S, hgen, hfin⟩ := Group.fg_iff.mp h.1
  obtain ⟨C, hC, hb⟩ := h.2 S hfin
  apply FormalConjecturesCheck.gromov_forward Γ
  refine ⟨S, hfin, hgen, C * 2 ^ d, d, by positivity, fun n hn ↦ ?_⟩
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  rw [GrowthFunction, ← wordBall_eq_CayleyBall S hfin n, mul_assoc, ← mul_pow]
  refine (hb n).2.trans ?_
  gcongr
  linarith

theorem growthTheorem : GrowthTheorem :=
  fun _ _ _ h ↦ h.virtuallyNilpotent

end OneSided
