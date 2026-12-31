module

public import OneSided.CoarseDynamics
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Choosing the block length for shadowing on the product cover

First choose the exponent in the almost linear estimate, then the block
length. The estimate for the other leg only needs to be finite at this
one fixed scale.
-/

@[expose] public section
open Function Filter Topology Real
namespace OneSided.SpectrumBridge

theorem source_scale {θ B : ℝ} (ht : 0 ≤ θ) (ht' : θ < 1) (hb : 1 ≤ B) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ C : ℝ, 0 < C → ∃ N : ℕ, 1 ≤ N ∧
      θ^N * (C * (2 * B^N) ^ (1+ε)) ≤ B^N := by
  have hb' : 0 < B := lt_of_lt_of_le zero_lt_one hb
  have hc : Continuous (fun t : ℝ => θ * B^t) :=
    continuous_const.mul (continuous_const.rpow continuous_id (fun _ => Or.inl hb'.ne'))
  have hl : ∀ᶠ t : ℝ in 𝓝[>] 0, θ * B^t < 1 :=
    ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
      (gt_mem_nhds (by simpa using ht'))
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨ε,he,h⟩ := (hp.and hl).exists
  refine ⟨ε,he,fun C _ => ?_⟩
  have hm := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h).mul_const
    (C * 2^(1+ε))
  have hh : ∀ᶠ n : ℕ in atTop, (θ * B^ε)^n * (C * 2^(1+ε)) < 1 :=
    hm.eventually (gt_mem_nhds (by simp))
  obtain ⟨N,hN,hN'⟩ := ((eventually_ge_atTop 1).and hh).exists
  refine ⟨N,hN,?_⟩
  calc
    _ = ((θ * B^ε)^N * (C * 2^(1+ε))) * B^N := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.rpow_add (pow_pos hb' N), Real.rpow_one,
        ← Real.rpow_natCast_mul hb'.le, mul_comm (N:ℝ) ε,Real.rpow_mul_natCast hb'.le,
        mul_pow]
      ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hN'.le

variable {X : Type*} [MetricSpace X] (F : X ≃ₜ X)

theorem source_growth {R H : ℝ} (hH : 1 ≤ H)
    (hf : ∀ x y, dist (F x) (F y) ≤ H * (1 + dist x y)) (u : ℕ → X)
    (hu : ∀ n, dist (F (u n)) (u (n+1)) ≤ R) (j m : ℕ) :
    1 + dist (F^[m] (u j)) (u (j+m)) ≤ (H + 1 + |R|)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iterate_succ_apply',← Nat.add_assoc,pow_succ']
    have hd := dist_nonneg (x := F^[m] (u j)) (y := u (j+m))
    apply le_trans _ (mul_le_mul_of_nonneg_left ih (by linarith [abs_nonneg R]))
    have h := (dist_triangle _ (F (u (j+m))) _).trans
      (add_le_add (hf (F^[m] (u j)) (u (j+m))) ((hu (j+m)).trans (le_abs_self R)))
    nlinarith [mul_nonneg (abs_nonneg R) hd]

end OneSided.SpectrumBridge
