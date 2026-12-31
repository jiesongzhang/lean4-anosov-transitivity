module

public import OneSided.BundleHolderLineBounded

/-!
# Complementary bounded subspaces

Apply the bounded solution operator to a sequence supported at time zero.
The jump separates each vector into a forward bounded and a backward
bounded component. Expansivity makes this decomposition unique.
-/

@[expose] public section
open Function Filter Topology
namespace OneSided.TorusLine

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {A : X ≃L[ℝ] X} (hA : LiftHyperbolic A.toLinearEquiv.toLinearMap)

include hA

theorem two_sided_zero {x : X} (h : x ∈ bounded A) (h' : x ∈ bounded A.symm) : x = 0 := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨D,hD⟩ := h'
  let u (n : ℤ) := (A^n) x
  have hstep (n : ℤ) : A (u n) = u (n+1) := by
    unfold u
    rw [add_comm,zpow_add,zpow_one]
    rfl
  have hb (n : ℤ) : ‖u n‖ ≤ max C D := by
    cases n with
    | ofNat n =>
      change ‖(A^(n:ℤ)) x‖ ≤ _
      rw [zpow_natCast]
      exact (hC n).trans (le_max_left _ _)
    | negSucc n =>
      change ‖(A^(-((n+1 : ℕ):ℤ))) x‖ ≤ _
      rw [zpow_neg,zpow_natCast,← inv_pow]
      exact (hD _).trans (le_max_right _ _)
  have e := SpectrumBridge.hyperbolic_bounded_zero A hA hstep ⟨max C D,hb⟩
  unfold u at e
  rw [zpow_zero] at e
  exact e

theorem split (x : X) : ∃ s ∈ bounded A, ∃ u ∈ bounded A.symm, s + u = x := by
  let v (i : ℤ) := if i = 0 then x else 0
  have hv (i : ℤ) : ‖v i‖ ≤ ‖x‖ := by unfold v; split <;> simp
  obtain ⟨C,_,h⟩ := SpectrumBridge.bounded_solution A hA (norm_nonneg x)
  obtain ⟨w,hw,he⟩ := h v hv
  have hs (n : ℕ) : (A^n) (w 1) = w (n+1) := by
    induction n with
    | zero => rw [pow_apply]; simp
    | succ n ih =>
      rw [pow_apply,iterate_succ_apply',← pow_apply,ih]
      have hi := he (n+1)
      rw [show v (n+1) = 0 by unfold v; rw [ite_eq_right (by omega)],sub_eq_zero] at hi
      simpa only [Nat.cast_succ] using hi
  have hu (n : ℕ) : (A.symm^n) (w 0) = w (-n) := by
    induction n with
    | zero => rw [pow_apply]; simp
    | succ n ih =>
      rw [pow_apply,iterate_succ_apply',← pow_apply,ih]
      apply A.injective
      rw [A.apply_symm_apply]
      have hi := he (-((n+1 : ℕ) : ℤ))
      rw [show v (-((n+1 : ℕ):ℤ)) = 0 by unfold v; rw [ite_eq_right (by omega)],sub_eq_zero] at hi
      rw [show -((n+1 : ℕ):ℤ)+1 = -(n:ℤ) by omega] at hi
      exact hi.symm
  have hm : w 1 ∈ bounded A := ⟨C,fun n => by rw [hs]; exact hw _⟩
  have hn : A (w 0) ∈ bounded A.symm := by
    refine ⟨max ‖A (w 0)‖ C,?_⟩
    rintro (_|n)
    · exact le_max_left _ _
    · rw [pow_apply,iterate_succ_apply,A.symm_apply_apply,← pow_apply,hu]
      exact (hw _).trans (le_max_right _ _)
  refine ⟨-w 1,(bounded A).neg_mem hm,A (w 0),hn,?_⟩
  rw [add_comm,← sub_eq_add_neg]
  simpa [v] using he 0

end OneSided.TorusLine
