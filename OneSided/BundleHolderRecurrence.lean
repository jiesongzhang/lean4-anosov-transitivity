module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.MetricSpace.Basic

/-!
# A local recurrence giving Hölder bounds

Only a uniform bound near the diagonal is needed. In the induction an
orbit pair that leaves this neighborhood at the next step is treated
using this bound at the current step.
-/

@[expose] public section
open Filter Topology
namespace OneSided.BundleHolder

theorem small_exponent {q L : ℝ} (hq : q < 1) (hL : 0 < L) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ q * L ^ α < 1 := by
  have hc : Continuous (fun t : ℝ => q * L^t) :=
    continuous_const.mul (continuous_const.rpow continuous_id (fun _ => Or.inl hL.ne'))
  have hl : ∀ᶠ t : ℝ in 𝓝[>] 0, q * L^t < 1 :=
    ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by simpa using hq))
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have hs : ∀ᶠ t : ℝ in 𝓝[>] 0, t ≤ 1 :=
    (eventually_le_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  exact (hp.and (hs.and hl)).exists


theorem rpow_mono_small {d α β : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hβ : 0 < β) (hα : β ≤ α) : d^α ≤ d^β := by
  rcases hd.eq_or_lt with h|h
  · rw [← h,Real.zero_rpow (hβ.trans_le hα).ne',Real.zero_rpow hβ.ne']
  · exact Real.rpow_le_rpow_of_exponent_ge h hd' hα

variable {X : Type*} [MetricSpace X]

theorem recurrence (f : X → X) (u : X → X → ℝ) {q δ K L B : ℝ}
    (hq : 0 ≤ q) (hq' : q < 1) (hδ : 0 < δ) (hK : 0 ≤ K)
    (hL : 1 ≤ L) (hB : 0 ≤ B)
    (hlip : ∀ x y, dist x y < δ → dist (f x) (f y) ≤ L * dist x y)
    (hb : ∀ x y, dist x y < δ → u x y ≤ K)
    (hs : ∀ x y, dist x y < δ → u x y ≤ B * dist x y + q * u (f x) (f y)) :
    ∃ C α : ℝ, 0 ≤ C ∧ 0 < α ∧ α ≤ 1 ∧
      ∀ x y, dist x y < δ → u x y ≤ C * dist x y ^ α := by
  have hl := zero_lt_one.trans_le hL
  obtain ⟨α,ha,ha',hα⟩ := small_exponent hq' hl
  let r := min (δ / L) 1
  have hr : 0 < r := by unfold r; positivity
  let C := max (K / r^α) (B / (1-q*L^α))
  have h₀ : 0 ≤ C := (div_nonneg hK (by positivity)).trans (le_max_left _ _)
  have h₁ : K ≤ C * r^α := (div_le_iff₀ (by positivity)).mp (le_max_left _ _)
  have h₂ : B + q * C * L^α ≤ C := by
    have hh : B ≤ C * (1-q*L^α) :=
      (div_le_iff₀ (sub_pos.mpr hα)).mp (le_max_right _ _)
    linarith
  have hu (n : ℕ) (x y : X) (hd : dist x y < δ) :
      u x y ≤ C * dist x y ^ α + q^n*K := by
    induction n generalizing x y with
    | zero =>
      rw [pow_zero,one_mul]
      exact (hb x y hd).trans (le_add_of_nonneg_left (by positivity))
    | succ n ih =>
      rcases lt_or_ge (dist x y) r with hm|hm
      · have hm' : dist (f x) (f y) < δ :=
          (hlip x y hd).trans_lt ((lt_div_iff₀' hl).mp (hm.trans_le (min_le_left _ _)))
        have hrp : dist x y ≤ dist x y ^ α := by
          simpa only [Real.rpow_one] using
            rpow_mono_small dist_nonneg (hm.le.trans (min_le_right _ _)) ha ha'
        have hpow : dist (f x) (f y) ^ α ≤ L^α * dist x y ^ α := by
          rw [← Real.mul_rpow hl.le dist_nonneg]
          exact Real.rpow_le_rpow dist_nonneg (hlip _ _ hd) ha.le
        calc
          _ ≤ B * dist x y + q * u (f x) (f y) := hs x y hd
          _ ≤ B * dist x y ^ α + q * (C * (L^α * dist x y^α) + q^n*K) := by
            gcongr
            exact (ih _ _ hm').trans (by gcongr)
          _ = (B + q * C * L^α) * dist x y^α + q^(n+1)*K := by ring
          _ ≤ _ := by gcongr
      · exact (hb x y hd).trans (h₁.trans (le_add_of_le_of_nonneg
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.le hm ha.le) h₀)
          (by positivity)))
  refine ⟨C,α,h₀,ha,ha',fun x y hd => ?_⟩
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').mul_const K).const_add
    (C * dist x y ^ α)
  rw [zero_mul,add_zero] at ht
  exact ge_of_tendsto ht (Eventually.of_forall fun n => hu n x y hd)

end OneSided.BundleHolder
