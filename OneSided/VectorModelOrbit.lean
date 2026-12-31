module

public import OneSided.VectorModelAdjoint
public import OneSided.VectorModelLog
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Integrating the nilpotent conjugation equation

Repeated adjoints give a finite chain of scalar derivatives. An elementary
Taylor identity therefore recovers the entire conjugation orbit from the
infinitesimal bracket, including the exponential fixed-point criterion.
-/

@[expose] public section

namespace OneSided

open Module

namespace LogCoordinates

/-- A finite derivative chain ending in the zero function has an exact
Taylor expansion. The proof only differentiates finite scalar sums. -/
theorem finite_derivative_chain (f : ℕ → ℝ → ℝ)
    (h : ∀ j t, HasDerivAt (f j) (f (j + 1) t) t)
    (k : ℕ) (hk : ∀ t, f k t = 0) (t : ℝ) :
    f 0 t = ∑ i ∈ Finset.range k, t ^ i / (i.factorial : ℝ) * f i 0 := by
  induction k generalizing f t with
  | zero => rw [hk, Finset.range_zero, Finset.sum_empty]
  | succ k ih =>
    let a (i : ℕ) (s : ℝ) := s ^ (i + 1) / ((i + 1).factorial : ℝ) * f (i + 1) 0
    let S (s : ℝ) := ∑ i ∈ Finset.range k, a i s
    have ha (i : ℕ) (s : ℝ) :
        HasDerivAt (a i) (s ^ i / (i.factorial : ℝ) * f (i + 1) 0) s := by
      have hh := ((hasDerivAt_pow (i + 1) s).div_const
        ((i + 1).factorial : ℝ)).mul_const (f (i + 1) 0)
      have hn : ((i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      simpa only [a, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul,
        mul_div_mul_left _ _ hn] using hh
    have hs (s : ℝ) : HasDerivAt S (f 1 s) s := by
      have he := ih (fun j => f (j + 1)) (fun j => h (j + 1)) hk s
      change f 1 s = _ at he
      rw [he]
      exact HasDerivAt.fun_sum (A := a) (fun i _ => ha i s)
    have hz (s : ℝ) : HasDerivAt (fun u => f 0 u - S u) 0 s := by
      have hh := (h 0 s).sub (hs s)
      rw [sub_self] at hh
      exact hh
    have he := is_const_of_deriv_eq_zero (fun s => (hz s).differentiableAt)
      (fun s => (hz s).deriv) t 0
    have hs0 : S 0 = 0 := by simp [S, a]
    rw [hs0, sub_zero, sub_eq_iff_eq_add] at he
    rw [he, Finset.sum_range_succ', add_comm]
    simp only [S, a, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]

end LogCoordinates

namespace ExponentialChart
open LogCoordinates

variable {G L : Type*} [Group G] [TopologicalSpace G] [LieRing L] [LieAlgebra ℝ L]
    [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
    [FiniteDimensional ℝ L] [LieModule.IsNilpotent L L]
    (D : ExponentialChart G L)

/-- The adjoint action is the algebraic exponential of the bracket
operator. Only the mixed derivative at the identity is part of the chart. -/
theorem adjoint_identity (x y : G) :
    D.log (x * y * x⁻¹) = adjointExp (D.log x) (D.log y) := by
  let := Module.restrictScalars ℚ ℝ L
  let N : End ℝ L := LieAlgebra.ad ℝ L (D.log x)
  obtain ⟨k, hk⟩ : IsNilpotent N := LieModule.isNilpotent_toEnd_of_isNilpotent ℝ L L _
  apply sub_eq_zero.mp
  by_contra h
  obtain ⟨p, hp, _⟩ := Submodule.exists_le_ker_of_notMem
    (p := (⊥ : Submodule ℝ L)) (fun hv => h ((Submodule.mem_bot ℝ).mp hv))
  let f (j : ℕ) (t : ℝ) := p ((N ^ j) (logConjugation D.log (D.log x) y t))
  have hf (j : ℕ) (s : ℝ) : HasDerivAt (f j) (f (j + 1) s) s := by
    have hd := D.conjugation_deriv (D.log x) y (p.comp (N ^ j)) s
    change HasDerivAt (f j) (p ((N ^ (j + 1)) (logConjugation D.log (D.log x) y s))) s
    rw [pow_succ, mul_apply_eq_comp]
    exact hd
  have hfk (s : ℝ) : f k s = 0 := by simp [f, hk]
  have he := finite_derivative_chain f hf k hfk 1
  simp only [f, logConjugation, one_smul, zero_smul, D.exp_zero,
    Homeomorph.symm_apply_apply, one_mul, inv_one, mul_one, pow_zero, one_apply_eq_self,
    one_pow, one_div] at he
  apply hp
  rw [map_sub, sub_eq_zero, he]
  change _ = p (IsNilpotent.exp N (D.log y))
  rw [IsNilpotent.exp_eq_sum hk, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, map_rat_smul, Rat.smul_def, Rat.cast_inv, Rat.cast_natCast]

/-- The exact commutation criterion in the same coordinates. -/
theorem commute_iff_bracket (x y : G) : Commute x y ↔ ⁅D.log x, D.log y⁆ = 0 :=
  commute_iff_log_bracket D.log D.log.injective D.adjoint_identity x y

theorem log_commute (x y : G) (h : Commute x y) : ⁅D.log x, D.log y⁆ = 0 :=
  (D.commute_iff_bracket x y).mp h

end ExponentialChart
end OneSided
