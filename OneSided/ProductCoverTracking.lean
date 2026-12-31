module

public import OneSided.ProductCoverPower

/-!
# Quantitative bracket estimates for bounded-error tracking

Each correction has a uniformly bounded unstable side and a stable
side growing more slowly than any superlinear power of the error.
-/

@[expose] public section

open Function Filter Set Metric Topology
namespace OneSided.ProductCover.Total

variable {M : Type} [MetricSpace M] [CompactSpace M] {g : M ≃ₜ M}
  {A : PathAtlas g} {U : PathAtlas g.symm} {h : Continuation A U}
  {hs : Dynamics.HasTwoSidedShadowing g} {x : M} {r : ℝ} [PreconnectedSpace M]
  {G : Total h hs x ≃ₜ Total h hs x}

theorem tracking (hr : 0 < r) (Q : Quantitative A U r) (hG : Semiconj proj G g) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ R : ℝ, ∃ K : ℝ, ∀ e w, dist e w ≤ R → ∃ z,
        (∀ n : ℕ, dist (G^[n] w) (G^[n] z) ≤ θ^n * (C * (1+dist e w)^(1+ε))) ∧
          ∀ n : ℕ, dist (G.symm^[n] e) (G.symm^[n] z) ≤ θ^n * K := by
  refine ⟨max A.θ U.θ,A.nonneg.trans (le_max_left _ _),max_lt A.lt U.lt,fun ε he => ?_⟩
  obtain ⟨C,hC,hS⟩ := stable_almost_linear (h := h) (hs := hs) (x := x) hr Q ε he
  refine ⟨C,hC,fun R => ?_⟩
  obtain ⟨K,hK⟩ := leg_bound (h := h) (hs := hs) (x := x) hr Q R
  refine ⟨K,fun e w hew => ⟨e.meet w,fun n => ?_,fun n => ?_⟩⟩
  · have eq : G^[n] (e.meet w) = (G^[n] e).meet (G^[n] w) := by
      induction n with
      | zero => rfl
      | succ n ih => rw [iterate_succ_apply',iterate_succ_apply',iterate_succ_apply',ih,map_meet hG]
    rw [eq,dist_comm e w]
    exact ((G^[n] w).stable_dist_le _).trans (((contracts hG n w e).1).trans
      (mul_le_mul (pow_le_pow_left₀ A.nonneg (le_max_left _ _) n) (hS w e)
        (w.ds_nonneg e) (pow_nonneg (A.nonneg.trans (le_max_left _ _)) _)))
  · have eq : G.symm^[n] (e.meet w) = (G.symm^[n] e).meet (G.symm^[n] w) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [iterate_succ_apply',iterate_succ_apply',iterate_succ_apply']
        apply G.injective
        rw [map_meet hG,G.apply_symm_apply,G.apply_symm_apply,G.apply_symm_apply,ih]
    rw [eq]
    exact ((G.symm^[n] e).unstable_dist_le _).trans (((contracts hG n e w).2).trans
      (mul_le_mul (pow_le_pow_left₀ U.nonneg (le_max_right _ _) n) (hK e w hew).1
        (e.du_nonneg w) (pow_nonneg (U.nonneg.trans (le_max_right _ _)) _)))

end OneSided.ProductCover.Total
