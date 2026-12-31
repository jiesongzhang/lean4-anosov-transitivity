module

public import OneSided.SpectrumBridgeCyclic

/-!
# Uniform global shadowing for hyperbolic linear maps

Solve all bounded defects at once by compactness of the product of
closed balls, using the period-independent finite solutions. Subtracting
the solution gives an exact orbit. No invariant splitting, adapted norm
or quantitative spectral gap is assumed.
-/

@[expose] public section

open Function Set Metric Dynamics
namespace OneSided.SpectrumBridge

theorem power_orbit {Y : Type*} [TopologicalSpace Y] (F : Y ≃ₜ Y)
    {u : ℤ → Y} (hu : ∀ n, F (u n) = u (n+1)) (n : ℤ) : (F^n) (u 0) = u n := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [add_comm,homeomorph_zpow_add_apply,zpow_one,ih,hu,add_comm]
  | pred n ih =>
    apply F.injective
    rw [hu,sub_add_cancel,← ih]
    have e := (zpow_add F 1 (-↑n - 1)).symm
    rw [zpow_one,show 1 + (-↑n - 1 : ℤ) = -↑n by omega] at e
    rw [← Homeomorph.mul_apply,e]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (A : X ≃L[ℝ] X) (hA : LiftHyperbolic A.toLinearEquiv.toLinearMap)

include hA

/-- Bounded right inverse for the complete inhomogeneous recurrence,
with a bound uniform over every bounded family of defects. -/
theorem bounded_solution {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℤ → X, (∀ n, ‖u n‖ ≤ R) →
      ∃ w : ℤ → X, (∀ n, ‖w n‖ ≤ C) ∧ ∀ n, A (w n) - w (n+1) = u n := by
  obtain ⟨C,hC,h⟩ := finite_solution A hA hR
  refine ⟨C,hC,fun u hu => ?_⟩
  let K := Set.pi univ (fun _ : ℤ => closedBall (0:X) C)
  have hk : IsCompact K := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  let S (n : ℤ) := {w : ℤ → X | A (w n) - w (n+1) = u n}
  have hs (n) : IsClosed (S n) := isClosed_eq
    ((A.continuous.comp (continuous_apply n)).sub (continuous_apply (n+1))) continuous_const
  have hf (s : Finset ℤ) : (K ∩ ⋂ n ∈ s, S n).Nonempty := by
    obtain ⟨w,hw,he⟩ := h u hu s
    exact ⟨w,fun n _ => mem_closedBall_zero_iff.mpr (hw n),mem_iInter₂.mpr he⟩
  obtain ⟨w,hw,he⟩ := hk.inter_iInter_nonempty S hs hf
  exact ⟨w,fun n => mem_closedBall_zero_iff.mp (hw n (mem_univ _)),mem_iInter.mp he⟩

theorem linear_shadow : GlobalShadow A.toHomeomorph := by
  intro R
  obtain ⟨C,_,h⟩ := bounded_solution A hA (le_max_left 0 R)
  refine ⟨C,fun u hu => ?_⟩
  let v (n : ℤ) := A (u n) - u (n+1)
  have hv (n) : ‖v n‖ ≤ max 0 R := by
    unfold v
    rw [← dist_eq_norm]
    exact (hu n).trans (le_max_right _ _)
  obtain ⟨w,hw,he⟩ := h v hv
  let z (n : ℤ) := u n - w n
  have hz (n) : A.toHomeomorph (z n) = z (n+1) := by
    change A (u n - w n) = u (n+1) - w (n+1)
    rw [map_sub]
    calc
      _ = u (n+1) - w (n+1) + (v n - (A (w n) - w (n+1))) := by unfold v; abel
      _ = _ := by rw [he,sub_self,add_zero]
  refine ⟨z 0,fun n => ?_⟩
  rw [power_orbit _ hz,dist_eq_norm,show z n - u n = -w n by unfold z; abel,norm_neg]
  exact hw n

/-- Full coarse dynamics of the linear target on the universal cover. -/
theorem hyperbolic_dynamics :
    GlobalShadow A.toHomeomorph ∧ BoundedExpansive A.toHomeomorph :=
  ⟨linear_shadow A hA,linear_expansive A hA⟩

end OneSided.SpectrumBridge
