module

public import OneSided.CrossExpansive
public import OneSided.PowerRates
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Quantitative closing at the original block rate

The Lipschitz shadow of a small cycle closes at the specified time by
expansivity. Its discrepancy at the last endpoint costs one extra jump.
The finite-segment estimate in the moving boxes then gives exponential
decay at the original cross rate, paying the coordinate constants once.
-/

@[expose] public section

open Function Metric
open scoped NNReal
namespace OneSided

variable {M S U : Type} [MetricSpace M] {g : M ≃ₜ M}

namespace CrossCharts

variable [MetricSpace S] [MetricSpace U] [BoundedSpace S] [BoundedSpace U]
  [CompleteSpace S] [CompleteSpace U] (C : CrossCharts g S U)

/-- Lift each index through all integer times. A jump bounded by `d`
can be traced at scale `2*d` unless the orbit is already exact. -/
theorem permutation_trace {ι : Type} (σ : Equiv.Perm ι) (q : ι → M)
    {d L : ℝ} (hd : 0 ≤ d) (hρ : 2*d ≤ C.ρ)
    (hL : C.A * (2 * C.B * (2*d) / (1 - (C.q : ℝ))) ≤ L)
    (hs : L + L ≤ C.ρ / 2) (hq : ∀ i, dist (g (q i)) (q (σ i)) ≤ d) :
    ∃ j : ι → M, Semiconj j σ g ∧ ∀ i, dist (j i) (q i) ≤ L := by
  rcases hd.eq_or_lt with e | hp
  · rw [← e] at hL hq
    simp only [mul_zero, zero_div] at hL
    exact ⟨q,fun i => (dist_le_zero.mp (hq i)).symm,fun i => by rwa [dist_self]⟩
  let ξ (i : ι) (k : ℤ) := q ((σ ^ k) i)
  have hjump (i : ι) (k : ℤ) : dist (g (ξ i k)) (ξ i (k+1)) < 2*d := by
    unfold ξ
    rw [add_comm k, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    exact (hq _).trans_lt (by linarith)
  choose j hj using fun i => C.trace hρ (ξ i) (hjump i)
  refine ⟨j, ?_, fun i => ?_⟩
  · intro i
    apply C.expansive.2
    intro k
    have h₁ := (hj (σ i) k).trans hL
    have h₂ := (hj i (k+1)).trans hL
    have shift : ξ i (k+1) = ξ (σ i) k := by
      unfold ξ
      rw [zpow_add, zpow_one, Equiv.Perm.mul_apply]
    rw [shift, Dynamics.homeomorph_zpow_add_apply, zpow_one] at h₂
    exact (dist_triangle_right _ _ (ξ (σ i) k)).trans ((add_le_add h₁ h₂).trans hs)
  · simpa only [ξ, zpow_zero, Homeomorph.one_apply, Equiv.Perm.one_apply] using
      (hj i 0).trans hL

/-- For one jump the orbit through the zeroth index shadows the cycle.
The endpoint at time `n` is estimated separately by the triangle inequality. -/
private theorem periodic_trace {n : ℕ} (hn : 0 < n) (x : M) {d L : ℝ}
    (hd : dist (g^[n] x) x ≤ d) (hρ : 2*d ≤ C.ρ)
    (hL : C.A * (2 * C.B * (2*d) / (1 - (C.q : ℝ))) ≤ L)
    (hs : L + L ≤ C.ρ / 2) :
    ∃ p, IsPeriodicPt g n p ∧ ∀ i ≤ n, dist (g^[i] x) (g^[i] p) ≤ L + d := by
  cases n with
  | zero => omega
  | succ n =>
    let q : Fin (n+1) → M := fun i => g^[i.val] x
    have hq : ∀ i, dist (g (q i)) (q (finRotate (n+1) i)) ≤ d := by
      rintro ⟨i,hi⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
      · rw [finRotate_of_lt hlt]
        change dist (g (g^[i] x)) (g^[i+1] x) ≤ d
        rw [iterate_succ_apply', dist_self]
        exact dist_nonneg.trans hd
      · rw [finRotate_last']
        change dist (g (g^[i] x)) x ≤ d
        rwa [← iterate_succ_apply' g i x]
    obtain ⟨j,hj,hnear⟩ := C.permutation_trace (finRotate (n+1)) q
      (dist_nonneg.trans hd) hρ hL hs hq
    have horbit (i : ℕ) (hi : i < n+1) : g^[i] (j 0) = j ⟨i,hi⟩ := by
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [iterate_succ_apply', ih (by omega), ← hj, finRotate_of_lt (by omega : i < n)]
    have hper : g^[n+1] (j 0) = j 0 := by
      rw [iterate_succ_apply', horbit n (by omega), ← hj, finRotate_last']
      rfl
    refine ⟨j 0,hper,fun i hi => ?_⟩
    rcases hi.lt_or_eq with hlt | rfl
    · rw [horbit i hlt, dist_comm]
      exact (hnear ⟨i,hlt⟩).trans (le_add_of_nonneg_right (dist_nonneg.trans hd))
    · rw [hper, dist_comm]
      exact (dist_triangle_right _ _ x).trans (add_le_add (hnear 0) hd)

/-- Uniform linear closing on the original system, with no change of rate. -/
theorem linear_closing :
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧ ∀ n : ℕ, 0 < n → ∀ x, dist (g^[n] x) x < δ →
      ∃ p, IsPeriodicPt g n p ∧ ∀ i ≤ n, dist (g^[i] x) (g^[i] p) ≤
        K * dist (g^[n] x) x * (C.q : ℝ) ^ min i (n-i) := by
  let L := 4 * C.A * C.B / (1 - (C.q : ℝ))
  have hL : 0 < L := div_pos (mul_pos (mul_pos (by norm_num) C.posA) C.posB)
    (sub_pos.mpr (NNReal.coe_lt_one.mpr C.lt))
  have hL' : 0 < L+1 := by linarith
  have hr : 0 < C.ρ / 4 := by linarith [C.pos]
  refine ⟨C.A * C.B * (L+1),min (C.ρ/2) (C.ρ/4/(L+1)),
    mul_pos (mul_pos C.posA C.posB) hL',lt_min (half_pos C.pos) (div_pos hr hL'),?_⟩
  intro n hn x hx
  let d := dist (g^[n] x) x
  have hd : 0 ≤ d := dist_nonneg
  have hρ : 2*d ≤ C.ρ := by linarith only [show d < C.ρ/2 from (lt_min_iff.mp hx).1]
  have hsmall : d * (L+1) < C.ρ / 4 := (lt_div_iff₀ hL').mp (lt_min_iff.mp hx).2
  have hc : C.A * (2 * C.B * (2*d) / (1 - (C.q : ℝ))) ≤ L * d := by
    unfold L
    exact le_of_eq (by ring)
  obtain ⟨p,hp,hnear⟩ := C.periodic_trace hn x (le_refl d) hρ hc (by linarith)
  have he : L*d + d < C.ρ := by linarith
  refine ⟨p,hp,fun i hi => ?_⟩
  have b := C.segment_bound (n := n) (x := x) (y := p)
    (fun j hj => (hnear j hj).trans_lt he) i hi
  have hmax : max (dist x p) (dist (g^[n] x) (g^[n] p)) ≤ L*d+d :=
    max_le (hnear 0 (Nat.zero_le n)) (hnear n le_rfl)
  apply b.trans
  apply (mul_le_mul_of_nonneg_left hmax
    (mul_nonneg (mul_nonneg C.posA.le (pow_nonneg C.q.coe_nonneg _)) C.posB.le)).trans
  unfold d
  exact le_of_eq (by ring)

end CrossCharts

namespace BlockCharts

variable [CompactSpace M] [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U] (B : BlockCharts g S U)

/-- The geometric rate is the sum of the block bound and the tolerance. -/
theorem linear_closing :
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧ ∀ n : ℕ, 0 < n → ∀ x, dist (g^[n] x) x < δ →
      ∃ p, IsPeriodicPt g n p ∧ ∀ i ≤ n, dist (g^[i] x) (g^[i] p) ≤
        K * dist (g^[n] x) x * ((B.a+B.b : ℝ≥0) : ℝ) ^ min i (n-i) := by
  obtain ⟨R,_,C,_,_,hq⟩ := B.boxes
  rw [← hq]
  exact C.linear_closing

/-- Shrink the return neighborhood to prescribe the tracking coefficient. -/
theorem exponential_closing :
    ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, 0 < n → ∀ x, dist (g^[n] x) x < δ →
      ∃ p, IsPeriodicPt g n p ∧ ∀ i ≤ n, dist (g^[i] x) (g^[i] p) ≤
        η * ((B.a+B.b : ℝ≥0) : ℝ) ^ min i (n-i) := by
  intro η hη
  obtain ⟨K,δ,hK,hδ,hclose⟩ := B.linear_closing
  refine ⟨min δ (η/K), lt_min hδ (div_pos hη hK),?_⟩
  intro n hn x hx
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hx
  obtain ⟨p,hp,hnear⟩ := hclose n hn x h₁
  refine ⟨p,hp,fun i hi => (hnear i hi).trans ?_⟩
  exact mul_le_mul_of_nonneg_right ((lt_div_iff₀' hK).mp h₂).le
    (pow_nonneg (B.a+B.b).coe_nonneg _)

end BlockCharts
end OneSided
