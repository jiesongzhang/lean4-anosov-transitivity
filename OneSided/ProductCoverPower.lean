module

public import OneSided.ProductCoverLinear
public import OneSided.OrbitMatching

/-!
# Coarse shadowing and passage between time scales

A finite block of a bounded-error pseudo-orbit has a uniform error
provided its starting point does. The converse direction inserts
exact iterates between successive vertices of the pseudo-orbit.
-/

@[expose] public section

open Function Filter Set Metric Topology Dynamics
namespace OneSided.ProductCover

variable {X : Type} [MetricSpace X] {F : X ≃ₜ X} {N : ℕ}

theorem power_zpow (F : X ≃ₜ X) (N : ℕ) : power F N = F^(N : ℤ) := by
  ext x
  rw [homeomorph_zpow_natCast_eq_iterate]
  rfl

theorem block_bound (hf : ∃ H : ℝ, 1 ≤ H ∧ ∀ x y, dist (F x) (F y) ≤ H * (1 + dist x y))
    (R C : ℝ) (N : ℕ) :
    ∃ K : ℝ, ∀ u : ℤ → X, (∀ n, dist (F (u n)) (u (n+1)) ≤ R) →
      ∀ (n : ℤ) z, dist z (u n) ≤ C → ∀ i : ℕ, i ≤ N →
        dist ((F^(i : ℤ)) z) (u (n+i)) ≤ K := by
  obtain ⟨H,hH,hl⟩ := hf
  induction N with
  | zero =>
    refine ⟨C,fun u _ n z hz i hi => ?_⟩
    simpa only [Nat.eq_zero_of_le_zero hi,Nat.cast_zero,zpow_zero,
      Homeomorph.one_apply,add_zero] using hz
  | succ N ih =>
    obtain ⟨K,hK⟩ := ih
    refine ⟨max C (H*(1+K)+R),fun u hu n z hz i hi => ?_⟩
    cases i with
    | zero => simpa using hz.trans (le_max_left C (H*(1+K)+R))
    | succ i =>
      have hh := hK u hu n z hz i (Nat.le_of_succ_le_succ hi)
      rw [Nat.cast_succ,← add_assoc,add_comm (i : ℤ),homeomorph_zpow_add_apply,zpow_one]
      exact (dist_triangle _ (F (u (n+i))) _).trans ((add_le_add
        ((hl _ _).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hh)
          (zero_le_one.trans hH))) (hu _)).trans (le_max_right _ _))

theorem shadow_of_power (hf : ∃ H : ℝ, 1 ≤ H ∧ ∀ x y, dist (F x) (F y) ≤ H * (1 + dist x y))
    (hN : 0 < N) (h : GlobalShadow (power F N)) : GlobalShadow F := by
  intro R
  obtain ⟨B,hB⟩ := block_bound hf R 0 N
  obtain ⟨D,hD⟩ := h B
  obtain ⟨K,hK⟩ := block_bound hf R D N
  refine ⟨K,fun u hu => ?_⟩
  let v : ℤ → X := fun n => u (N*n)
  have hv (n) : dist (power F N (v n)) (v (n+1)) ≤ B := by
    simp only [v,power_zpow,mul_add,mul_one]
    exact hB u hu _ _ (dist_self _).le N le_rfl
  obtain ⟨z,hz⟩ := hD v hv
  refine ⟨z,fun n => ?_⟩
  have hN' : 0 < (N : ℤ) := by exact_mod_cast hN
  have hr := Int.emod_nonneg n hN'.ne'
  have hl := Int.emod_lt_of_pos n hN'
  have hi : (n % (N : ℤ)).toNat ≤ N := by omega
  have he := hK u hu _ _ (hz (n/N)) _ hi
  rw [Int.toNat_of_nonneg hr,power_zpow,← zpow_mul,← homeomorph_zpow_add_apply,
    Int.mul_ediv_add_emod,add_comm,Int.mul_ediv_add_emod] at he
  exact he

theorem expansive_power (hf : ∃ H : ℝ, 1 ≤ H ∧ ∀ x y, dist (F x) (F y) ≤ H * (1 + dist x y))
    (hN : 0 < N) (h : BoundedExpansive F) : BoundedExpansive (power F N) := by
  rintro x y ⟨C,hC⟩
  obtain ⟨K,hK⟩ := block_bound hf 0 C N
  let u : ℤ → X := fun n => (F^n) y
  have hu (n) : dist (F (u n)) (u (n+1)) ≤ 0 := by
    simp only [u,add_comm n,homeomorph_zpow_add_apply,zpow_one,dist_self,le_refl]
  refine h x y ⟨K,fun n => ?_⟩
  have hN' : 0 < (N : ℤ) := by exact_mod_cast hN
  have hr := Int.emod_nonneg n hN'.ne'
  have hl := Int.emod_lt_of_pos n hN'
  have hi : (n % (N : ℤ)).toNat ≤ N := by omega
  simp only [power_zpow,← zpow_mul] at hC
  have he := hK u hu _ _ (hC (n/N)) _ hi
  rw [Int.toNat_of_nonneg hr,← homeomorph_zpow_add_apply,
    Int.mul_ediv_add_emod,add_comm,Int.mul_ediv_add_emod] at he
  exact he

theorem shadow_power (hN : 0 < N) (h : GlobalShadow F) : GlobalShadow (power F N) := by
  intro R
  obtain ⟨C,hC⟩ := h R
  refine ⟨C,fun u hu => ?_⟩
  let v : ℤ → X := fun n => (F^(n % N)) (u (n/N))
  have hN' : 0 < (N : ℤ) := by exact_mod_cast hN
  have hv (n : ℤ) : dist (F (v n)) (v (n+1)) ≤ R := by
    have hr := Int.emod_nonneg n hN'.ne'
    have hl := Int.emod_lt_of_pos n hN'
    have hi := Int.mul_ediv_add_emod n N
    have ha : F (v n) = (F^(n % N + 1)) (u (n/N)) := by
      rw [add_comm,homeomorph_zpow_add_apply,zpow_one]
    rw [ha]
    by_cases he : n % N + 1 = N
    · have hj : n + 1 = N * (n/N+1) := by rw [mul_add,mul_one]; omega
      rw [he,← power_zpow]
      simp only [v,hj,Int.mul_emod_right,Int.mul_ediv_cancel_left _ hN'.ne',
        zpow_zero,Homeomorph.one_apply]
      exact hu _
    have hj : n + 1 = (n % N + 1) + N * (n/N) := by omega
    have h₁ : 0 ≤ n % N + 1 := by omega
    have h₂ : n % N + 1 < N := by omega
    simp only [v,hj,Int.add_mul_emod_self_left,Int.add_mul_ediv_left _ _ hN'.ne',
      Int.ediv_eq_zero_of_lt h₁ h₂,Int.emod_eq_of_lt h₁ h₂,zero_add,dist_self]
    exact dist_nonneg.trans (hu 0)
  obtain ⟨z,hz⟩ := hC v hv
  refine ⟨z,fun n => ?_⟩
  rw [power_zpow,← zpow_mul]
  simpa only [v,Int.mul_emod_right,Int.mul_ediv_cancel_left _ hN'.ne',zpow_zero,
    Homeomorph.one_apply] using hz (N*n)

end OneSided.ProductCover
