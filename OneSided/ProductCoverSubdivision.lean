module

public import OneSided.ProductCoverLegs

/-!
# Uniform subdivision and the first contraction time

The subdivision bound needs no regularity of the quantity being
estimated. For the time estimate we compare powers directly and use
an integer polynomial exponent.
-/

@[expose] public section

open Function Filter Set Metric Topology
open scoped unitInterval
namespace OneSided.ProductCover

theorem subarc {a b t : I} (ht : t ∈ uIcc a b) : dist t a ≤ dist a b := by
  rw [dist_comm t]
  have h : (t : ℝ) ∈ uIcc (a : ℝ) (b : ℝ) := by
    rw [mem_uIcc] at ht ⊢
    exact ht
  exact Real.dist_left_le_of_mem_uIcc h

/-- Sum uniform increments without assuming rectifiability of the
projected path in its intrinsic metric. -/
theorem subdivide {Y : Type*} [MetricSpace Y] {D ξ K : ℝ}
    (hD : 0 ≤ D) (hξ : 0 < ξ) (hK : 0 ≤ K) (f : I → Y)
    (step : ∀ a b, D * dist a b ≤ ξ → dist (f a) (f b) ≤ K) (s t : I) :
    dist (f s) (f t) ≤ (1 + D / ξ) * K := by
  let n := ⌊D / ξ⌋₊ + 1
  have hn : 0 < (n : ℝ) := by unfold n; positivity
  have hn' : D / ξ < (n : ℝ) := by
    simpa only [n,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one (D / ξ)
  have hn'' : (n : ℝ) ≤ 1 + D / ξ := by
    rw [add_comm (1 : ℝ),show (n : ℝ) = (⌊D / ξ⌋₊ : ℝ) + 1 by simp [n]]
    exact add_le_add (Nat.floor_le (by positivity)) le_rfl
  let v (i : ℕ) := (s : ℝ) + ((i : ℝ)/n) * ((t : ℝ) - s)
  let u (i : ℕ) := projIcc (0 : ℝ) 1 zero_le_one (v i)
  have h₀ : u 0 = s := by simp [u,v]
  have h₁ : u n = t := by simp [u,v,hn.ne',show (s : ℝ) + ((t : ℝ) - s) = t by ring]
  have hd (i : ℕ) : D * dist (u i) (u (i+1)) ≤ ξ := by
    have hi : dist (u i) (u (i+1)) ≤ dist (v i) (v (i+1)) := by
      simpa only [NNReal.coe_one,one_mul] using
        (LipschitzWith.projIcc (a := 0) (b := 1) zero_le_one).dist_le_mul (v i) (v (i+1))
    apply (mul_le_mul_of_nonneg_left hi hD).trans
    have he : v (i+1) - v i = ((t : ℝ) - s) / n := by
      simp only [v,Nat.cast_add,Nat.cast_one]
      ring
    have hab : |(t : ℝ) - s| ≤ 1 := abs_le.mpr (by
      constructor <;> linarith only [s.2.1,s.2.2,t.2.1,t.2.2])
    rw [dist_comm,Real.dist_eq,he,abs_div,abs_of_pos hn,← mul_div_assoc]
    exact (div_le_iff₀ hn).mpr ((mul_le_of_le_one_right hD hab).trans
      (((div_lt_iff₀ hξ).mp hn').le.trans_eq (mul_comm _ _)))
  have hsum (i : ℕ) : dist (f s) (f (u i)) ≤ (i : ℝ) * K := by
    induction i with
    | zero => simp [h₀]
    | succ i ih =>
      rw [Nat.cast_succ,add_mul,one_mul]
      exact (dist_triangle _ (f (u i)) _).trans (add_le_add ih (step _ _ (hd i)))
  simpa only [h₁] using (hsum n).trans (mul_le_mul_of_nonneg_right hn'' hK)

/-- The first time at which the stable tube fits. The expansion
cost at this same time is polynomial in its initial width. -/
theorem contraction_time {θ H ξ : ℝ} (hθ : 0 < θ) (hlt : θ < 1)
    (hH : 1 ≤ H) (hξ : 0 < ξ) (hξ' : ξ ≤ 1) :
    ∃ C p : ℝ, 0 < C ∧ 0 < p ∧ ∀ S : ℝ, 1 ≤ S →
      ∃ m : ℕ, θ ^ m * S ≤ ξ ∧ H ^ m ≤ C * S ^ p := by
  have hi := (one_lt_inv₀ hθ).mpr hlt
  obtain ⟨p,hp⟩ := pow_unbounded_of_one_lt H hi
  have hp' : 0 < p := Nat.pos_of_ne_zero (by
    intro he
    rw [he,pow_zero] at hp
    exact hp.not_ge hH)
  refine ⟨(θ⁻¹ / ξ) ^ p,(p : ℝ),by positivity,by positivity,?_⟩
  intro S hS
  have hs : 1 ≤ S / ξ := (one_le_div hξ).mpr (hξ'.trans hS)
  have ht : ∃ n : ℕ, S / ξ ≤ θ⁻¹ ^ n := by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (S / ξ) hi
    exact ⟨n,hn.le⟩
  let m := Nat.find ht
  have hm : S / ξ ≤ θ⁻¹ ^ m := Nat.find_spec ht
  have hmax : θ⁻¹ ^ m ≤ θ⁻¹ / ξ * S := by
    rw [show θ⁻¹ / ξ * S = θ⁻¹ * (S / ξ) by ring]
    cases he : m with
    | zero => rw [pow_zero]; exact one_le_mul_of_one_le_of_one_le hi.le hs
    | succ n =>
      have hn : n < Nat.find ht := by change n < m; rw [he]; exact Nat.lt_succ_self n
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left (not_le.mp (Nat.find_min ht hn)).le (by positivity)
  refine ⟨m,?_,?_⟩
  · rw [inv_pow,le_inv_comm₀ (zero_lt_one.trans_le hs) (by positivity),inv_div] at hm
    rw [mul_comm]
    exact (le_div_iff₀' (zero_lt_one.trans_le hS)).mp hm
  · calc
      H ^ m ≤ (θ⁻¹ ^ p) ^ m := pow_le_pow_left₀ (zero_le_one.trans hH) hp.le _
      _ = (θ⁻¹ ^ m) ^ p := by rw [← pow_mul,mul_comm, pow_mul]
      _ ≤ (θ⁻¹ / ξ * S) ^ p := pow_le_pow_left₀ (by positivity) hmax _
      _ = _ := by rw [mul_pow,Real.rpow_natCast]

end OneSided.ProductCover
