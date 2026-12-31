module

public import OneSided.SpectrumBridgeLinearExpansive

/-!
# Uniform lower bound on defects of normalized full orbits

We work in the compact product of closed unit balls. If the defect could
be arbitrarily small for sequences normalized at the origin, a compactness
argument would produce a bounded, nonzero complete orbit.
-/

@[expose] public section

open Function Set Metric
namespace OneSided.SpectrumBridge

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (A : X ≃L[ℝ] X)

theorem linear_gap (hA : LiftHyperbolic A.toLinearEquiv.toLinearMap) :
    ∃ δ > (0:ℝ), ∀ u : ℤ → X, (∀ n, ‖u n‖ ≤ 1) → ‖u 0‖ = 1 →
      ∃ n, δ < ‖A (u n) - u (n+1)‖ := by
  by_contra! h
  let K := (Set.pi univ (fun _ : ℤ => closedBall (0:X) 1)) ∩ {u | ‖u 0‖ = 1}
  have hk : IsCompact K := (isCompact_univ_pi (fun _ : ℤ => isCompact_closedBall (0:X) 1)).inter_right
    (isClosed_eq (continuous_apply 0).norm continuous_const)
  let J := {r : ℝ // 0 < r}
  let S (r : J) := ⋂ n : ℤ, {u : ℤ → X | ‖A (u n) - u (n+1)‖ ≤ r.val}
  have hs (r) : IsClosed (S r) := isClosed_iInter fun n =>
    isClosed_le ((A.continuous.comp (continuous_apply n)).sub
      (continuous_apply (n+1))).norm continuous_const
  have hfin (s : Finset J) : (K ∩ ⋂ r ∈ s, S r).Nonempty := by
    let v : J := ⟨1,zero_lt_one⟩
    obtain ⟨r,_,hr⟩ := Finset.exists_min_image (insert v s) Subtype.val
      (Finset.insert_nonempty _ _)
    obtain ⟨u,hu,he,hg⟩ := h r.val r.property
    exact ⟨u,⟨fun n _ => mem_closedBall_zero_iff.mpr (hu n),he⟩,
      mem_iInter₂.mpr fun t ht => mem_iInter.mpr fun n =>
        (hg n).trans (hr t (Finset.mem_insert_of_mem ht))⟩
  obtain ⟨u,⟨hu,he⟩,hg⟩ := hk.inter_iInter_nonempty S hs hfin
  have hz (n) : A (u n) = u (n+1) := by
    by_contra hn
    have hb := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
    have ht := mem_iInter.mp hg ⟨_,half_pos hb⟩
    exact (half_lt_self hb).not_ge (mem_iInter.mp ht n)
  have h0 := hyperbolic_bounded_zero A hA hz
    ⟨1,fun n => mem_closedBall_zero_iff.mp (hu n (mem_univ _))⟩
  change ‖u 0‖ = 1 at he
  rw [h0,norm_zero] at he
  exact zero_ne_one he

/-- A single largest value suffices for normalization, so the bound
is independent of the period of a periodic solution. -/
theorem linear_apriori (hA : LiftHyperbolic A.toLinearEquiv.toLinearMap)
    {R : ℝ} (hR : 0 ≤ R) : ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℤ → X,
      (∃ j, ∀ n, ‖u n‖ ≤ ‖u j‖) →
      (∀ n, ‖A (u n) - u (n+1)‖ ≤ R) → ∀ n, ‖u n‖ ≤ C := by
  obtain ⟨δ,hδ,hgap⟩ := linear_gap A hA
  refine ⟨R/δ,div_nonneg hR hδ.le,?_⟩
  rintro u ⟨j,hj⟩ he n
  apply (hj n).trans
  by_contra! hn
  let M := ‖u j‖
  have hM : 0 < M := (div_nonneg hR hδ.le).trans_lt hn
  let w (k : ℤ) := M⁻¹ • u (j+k)
  have hw (k) : ‖w k‖ ≤ 1 := by
    rw [show w k = M⁻¹ • u (j+k) from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hM)]
    exact (inv_mul_le_iff₀ hM).mpr (by rw [mul_one]; exact hj _)
  have hw₀ : ‖w 0‖ = 1 := by
    unfold w
    rw [add_zero,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hM)]
    exact inv_mul_cancel₀ hM.ne'
  obtain ⟨k,hk⟩ := hgap w hw hw₀
  unfold w at hk
  rw [← add_assoc,map_smul,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hM),
    lt_inv_mul_iff₀ hM] at hk
  exact ((div_lt_iff₀ hδ).mp hn).not_ge (hk.le.trans (he _))

end OneSided.SpectrumBridge
