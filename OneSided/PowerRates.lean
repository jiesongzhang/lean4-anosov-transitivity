module

public import OneSided.CrossCharts
public import OneSided.LeafCore
public import Mathlib.Data.Finset.Max

/-!
# Hyperbolicity on large powers from one-step cross charts

Lift two finite orbit segments to the charts centered on the first.
A positive maximum of the lift distances must occur at an endpoint.
Every step into the interior then gains a factor of the one-step
contraction. Returning to the original metric costs the two chart
constants only once, irrespective of the segment length.
-/

@[expose] public section

open Function Metric Filter Topology
open scoped NNReal
namespace OneSided.CrossCharts

variable {M S U : Type} [MetricSpace M] [MetricSpace S] [MetricSpace U]
  {g : M ≃ₜ M} (C : CrossCharts g S U)

/-- The original orbit distances give the two endpoint bounds. All
intermediate estimates use the chart metrics. -/
theorem segment_bound {x y : M} {n : ℕ}
    (h : ∀ i ≤ n, dist (g^[i] x) (g^[i] y) < C.ρ) (j : ℕ) (hj : j ≤ n) :
    dist (g^[j] x) (g^[j] y) ≤ C.A * (C.q : ℝ) ^ min j (n-j) * C.B *
      max (dist x y) (dist (g^[n] x) (g^[n] y)) := by
  have lift (i : ℕ) : ∃ z, i ≤ n → C.φ (g^[i] x) z = g^[i] y ∧
      dist C.o z ≤ C.B * dist (g^[i] x) (g^[i] y) := by
    by_cases hi : i ≤ n
    · obtain ⟨z,hz⟩ := C.lift _ _ (h i hi)
      exact ⟨z, fun _ => hz⟩
    exact ⟨C.o, fun hi' => (hi hi').elim⟩
  choose z hz using lift
  let d (i : ℕ) := dist C.o (z i)
  let D := C.B * max (dist x y) (dist (g^[n] x) (g^[n] y))
  have step (i : ℕ) (hi : i < n) :
      max (dist C.o.1 (z (i+1)).1) (dist C.o.2 (z i).2) ≤ C.q * max (d i) (d (i+1)) := by
    apply C.pair (iterate_succ_apply' (⇑g) i x).symm
    rw [(hz i hi.le).1, (hz (i+1) hi).1, iterate_succ_apply']
  have middle (i : ℕ) (hi : i+2 ≤ n) {R : ℝ}
      (h₀ : d i ≤ R) (h₁ : d (i+1) ≤ R) (h₂ : d (i+2) ≤ R) :
      d (i+1) ≤ C.q * R :=
    max_le ((max_le_iff.mp (step i (by omega))).1.trans
        (mul_le_mul_of_nonneg_left (max_le h₀ h₁) C.q.coe_nonneg))
      ((max_le_iff.mp (step (i+1) hi)).2.trans
        (mul_le_mul_of_nonneg_left (max_le h₁ h₂) C.q.coe_nonneg))
  have bound (i : ℕ) (hi : i ≤ n) : d i ≤ D := by
    have hex : (Finset.range (n+1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image _ d hex
    have hm' : m ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    have top (l : ℕ) (hl : l ≤ n) : d l ≤ d m :=
      hmax l (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))
    apply (top i hi).trans
    rcases eq_or_ne m n with e | ne
    · rw [e]
      exact (hz n le_rfl).2.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) C.posB.le)
    cases m with
    | zero =>
      exact (hz 0 (Nat.zero_le _)).2.trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) C.posB.le)
    | succ m =>
      have b := middle m (by omega) (top m (by omega)) le_rfl (top (m+2) (by omega))
      have hn : 0 ≤ D := mul_nonneg C.posB.le (le_max_of_le_left dist_nonneg)
      by_contra! hp
      exact (mul_lt_of_lt_one_left (hn.trans_lt hp) (NNReal.coe_lt_one.mpr C.lt)).not_ge b
  have inward (k : ℕ) : ∀ i, k ≤ i → i+k ≤ n → d i ≤ (C.q : ℝ) ^ k * D := by
    induction k with
    | zero =>
      intro i _ hi
      rw [pow_zero, one_mul]
      exact bound i hi
    | succ k ih =>
      rintro (_ | i) hlo hhi
      · omega
      rw [pow_succ', mul_assoc]
      exact middle i (by omega) (ih i (by omega) (by omega))
        (ih (i+1) (by omega) (by omega)) (ih (i+2) (by omega) (by omega))
  have b := inward (min j (n-j)) j (min_le_left _ _) (by omega)
  have hb := (C.chart (g^[j] x) C.o (z j)).trans (mul_le_mul_of_nonneg_left b C.posA.le)
  unfold D at hb
  rwa [C.center, (hz j hj).1, ← mul_assoc, ← mul_assoc] at hb

private theorem iterate_lip {k : M → M} (h : LocallyLipschitz k) (n : ℕ) :
    LocallyLipschitz (k^[n]) := by
  induction n with
  | zero => exact LocallyLipschitz.id
  | succ n ih => exact ih.comp h

variable [CompactSpace M]

/-- Center a segment of length `2N` at time zero. Nearby endpoints lift
throughout this fixed window by continuity. -/
theorem power_hyperbolic (hf : LocallyLipschitz g) (hi : LocallyLipschitz g.symm)
    {N : ℕ} (gap : C.A * (C.q : ℝ) ^ N * C.B < 1) :
    Nonempty (LocalHyperbolicity (power g N)) := by
  apply LocalHyperbolicity.of_local (g := power g N) (iterate_lip hf N) (iterate_lip hi N)
  intro x
  have h₀ := mul_nonneg (mul_nonneg C.posA.le (pow_nonneg C.q.coe_nonneg N)) C.posB.le
  obtain ⟨θ,ht,hθ⟩ := exists_between gap
  refine ⟨θ, h₀.trans_lt ht, hθ, ?_⟩
  let k (i : ℕ) (u : M) := g^[i] (g.symm^[N] u)
  have near : ∀ᶠ p : M × M in 𝓝 (x,x), ∀ i ≤ N+N, dist (k i p.1) (k i p.2) < C.ρ := by
    apply (eventually_all_finite (Set.finite_Iic (N+N))).mpr
    intro i _
    have hc : Continuous (k i) := (g.continuous.iterate i).comp (g.symm.continuous.iterate N)
    exact ((hc.comp continuous_fst).dist (hc.comp continuous_snd)).continuousAt.eventually
      (gt_mem_nhds (by simp [C.pos]))
  filter_upwards [near] with p hp
  have b := C.segment_bound (x := g.symm^[N] p.1) (y := g.symm^[N] p.2)
    (n := N+N) hp N (by omega)
  have cancel := (show LeftInverse (⇑g) (⇑g.symm) from g.right_inv).iterate N
  rw [iterate_add_apply, iterate_add_apply, cancel, cancel, Nat.add_sub_cancel, min_self] at b
  exact b.trans (mul_le_mul_of_nonneg_right ht.le (le_max_of_le_left dist_nonneg))

include C in
/-- No numerical comparison between the one-step contraction and the
chart constants is needed for all sufficiently large iterates. -/
theorem eventually_power_rates (hf : LocallyLipschitz g) (hi : LocallyLipschitz g.symm) :
    ∀ᶠ N : ℕ in atTop, Nonempty (LocalHyperbolicity (power g N)) := by
  have h : Tendsto (fun N : ℕ => C.A * (C.q : ℝ) ^ N * C.B) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one C.q.coe_nonneg
      (NNReal.coe_lt_one.mpr C.lt)).const_mul C.A).mul_const C.B
  exact (h.eventually_lt_const zero_lt_one).mono fun _ he => C.power_hyperbolic hf hi he

include C in
/-- A positive iterate has both orbit rates. -/
theorem power_rates (hf : LocallyLipschitz g) (hi : LocallyLipschitz g.symm) :
    ∃ N : ℕ, 0 < N ∧ Nonempty (LocalHyperbolicity (power g N)) :=
  ((eventually_gt_atTop 0).and (C.eventually_power_rates hf hi)).exists

end OneSided.CrossCharts
