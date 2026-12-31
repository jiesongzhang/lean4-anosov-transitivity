module

public import Mathlib.RingTheory.Nilpotent.Exp
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Algebra.Rat

/-!
# A nilpotent exponential and its fixed vectors

A nilpotent endomorphism and its exponential minus the identity have
the same kernel. This supplies the commutation-of-logarithms step of
the lattice argument from the adjoint identity.
-/

@[expose] public section

namespace OneSided

open Module

section Nilpotent
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Module ℚ V]

/-- At height two the exponential has just two terms. -/
theorem exp_apply_of_square_zero {N : End R V} (hn : IsNilpotent N) {v : V}
    (hv : N (N v) = 0) : IsNilpotent.exp N v = v + N v := by
  have h : (N ^ 2) • v = 0 := by
    rw [End.smul_def, pow_two, mul_apply_eq_comp, hv]
  have he := IsNilpotent.exp_smul_eq_sum h hn
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one, one_smul,
    End.smul_def, one_apply_eq_self] using he

/-- No nontrivial periodic increase can be hidden in the higher terms.
Descending induction on the height of v uses commutation with N. -/
theorem nilpotent_exp_fixed_iff {N : End R V} (hn : IsNilpotent N) (v : V) :
    IsNilpotent.exp N v = v ↔ N v = 0 := by
  constructor
  · have hc : IsNilpotent.exp N ∘ₗ N = N ∘ₗ IsNilpotent.exp N :=
      End.commute_exp_left_of_commute hn hn rfl
    obtain ⟨k, hk⟩ := hn
    have hm : (N ^ k) v = 0 := by rw [hk, LinearMap.zero_apply]
    have hn : IsNilpotent N := ⟨k, hk⟩
    clear hk
    induction k generalizing v with
    | zero =>
      rw [pow_zero, one_apply_eq_self] at hm
      intro _
      rw [hm, map_zero]
    | succ k ih =>
      intro he
      have hm' : (N ^ k) (N v) = 0 := by
        rwa [pow_succ, mul_apply_eq_comp] at hm
      have he' : IsNilpotent.exp N (N v) = N v := by
        change (IsNilpotent.exp N ∘ₗ N) v = _
        rw [hc, LinearMap.comp_apply, he]
      have h2 := ih (N v) hm' he'
      rw [exp_apply_of_square_zero hn h2] at he
      exact add_left_cancel (he.trans (add_zero _).symm)
  · intro h
    rw [exp_apply_of_square_zero hn (by rw [h, map_zero]), h, add_zero]

end Nilpotent

section Adjoint
variable {G L : Type*} [Group G] [LieRing L] [LieAlgebra ℝ L]

/-- The finite algebraic exponential of the adjoint, with rational
scalars obtained from the real structure of the Lie algebra. -/
noncomputable def adjointExp (X : L) : End ℝ L :=
  letI := Module.restrictScalars ℚ ℝ L
  IsNilpotent.exp (LieAlgebra.ad ℝ L X)

variable [LieModule.IsNilpotent L L]

theorem adjointExp_fixed_iff (X Y : L) :
    adjointExp X Y = Y ↔ ⁅X, Y⁆ = 0 := by
  let := Module.restrictScalars ℚ ℝ L
  exact nilpotent_exp_fixed_iff (LieModule.isNilpotent_toEnd_of_isNilpotent ℝ L L X) Y

/-- Under the standard adjoint identity, group commutation is equivalent
to the vanishing of the bracket of the logarithms. -/
theorem commute_iff_log_bracket (log : G → L) (hinj : Function.Injective log)
    (had : ∀ x y, log (x * y * x⁻¹) = adjointExp (log x) (log y)) (x y : G) :
    Commute x y ↔ ⁅log x, log y⁆ = 0 := by
  rw [← adjointExp_fixed_iff, ← had, hinj.eq_iff, mul_inv_eq_iff_eq_mul]
  rfl

/-- The direction used for lattice logarithms does not require injectivity. -/
theorem log_bracket_of_commute (log : G → L)
    (had : ∀ x y, log (x * y * x⁻¹) = adjointExp (log x) (log y))
    (x y : G) (hxy : Commute x y) : ⁅log x, log y⁆ = 0 := by
  rw [← adjointExp_fixed_iff, ← had, hxy.eq, mul_inv_cancel_right]

end Adjoint
end OneSided
