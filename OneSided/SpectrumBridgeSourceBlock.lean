module

public import OneSided.SpectrumBridgeSourceScale

/-!
# Finite shadowing on successive blocks

When appending a block, the change at a past time decays exponentially
in the distance to the new endpoint. We reserve a geometric error
budget in the induction hypothesis so the final bound is independent
of the number of blocks.
-/

@[expose] public section
open Function
namespace OneSided.SpectrumBridge

variable {X : Type*} [MetricSpace X] (F : X ≃ₜ X)
    {θ B S K E : ℝ} {N : ℕ}

theorem block_error (ht : 0 ≤ θ) (ht' : θ < 1) (hN : 1 ≤ N)
    (hK : 0 ≤ K) (hE : E = K / (1-θ)) (n : ℕ) :
    θ^(n+N) * K + θ^(n+N) * E ≤ θ^n * E := by
  have hE' : 0 ≤ E := hE ▸ div_nonneg hK (by linarith)
  have h := pow_le_pow_of_le_one ht ht'.le hN
  rw [pow_one] at h
  have hmul : E * (1-θ) = K := by rw [hE,div_mul_cancel₀ _ (by linarith)]
  rw [pow_add,← mul_add,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg ht n)
  exact (mul_le_mul_of_nonneg_right h (add_nonneg hK hE')).trans (by linarith [mul_le_of_le_one_left hK ht'.le])

theorem block_advance (ht : 0 ≤ θ) (ht' : θ < 1) (hb : 1 ≤ B)
    (hN : 1 ≤ N) (hS : 0 ≤ S) (hK : 0 ≤ K) (hE : E = K / (1-θ))
    (u : ℕ → X) (hu : ∀ j m, 1 + dist (F^[m] (u j)) (u (j+m)) ≤ B^m)
    (j : ℕ) (v z : X)
    (hv : ∀ n : ℕ, dist (F^[n] (u j)) (F^[n] v) ≤ θ^n * S)
    (hp : ∀ i ≤ j, dist (F.symm^[j-i] v) (u i) + θ^(j-i) * E ≤ S+B^N+K+E)
    (hz : ∀ n : ℕ, dist (F.symm^[n] (F^[N] v)) (F.symm^[n] z) ≤ θ^n * K)
    (i : ℕ) (hi : i ≤ j+N) :
    dist (F.symm^[j+N-i] z) (u i) + θ^(j+N-i) * E ≤ S+B^N+K+E := by
  have hE' : 0 ≤ E := hE ▸ div_nonneg hK (by linarith)
  have hf : LeftInverse (⇑F.symm) (⇑F) := F.left_inv
  have hc := hz (j+N-i)
  rw [dist_comm] at hc
  apply le_trans (add_le_add_left
    ((dist_triangle _ (F.symm^[j+N-i] (F^[N] v)) _).trans (add_le_add_left hc _)) _)
  rcases le_total i j with hij | hji
  · rw [show j+N-i = j-i+N by omega,iterate_add_apply,(hf.iterate N) v]
    linarith [hp i hij,block_error ht ht' hN hK hE (j-i)]
  · have heq : F.symm^[j+N-i] (F^[N] v) = F^[i-j] v := by
      have h : F^[N] v = F^[j+N-i] (F^[i-j] v) := by
        rw [← iterate_add_apply,show j+N-i+(i-j) = N by omega]
      rw [h,(hf.iterate _) _]
    rw [heq]
    have hu' := (hu j (i-j)).trans (pow_le_pow_right₀ hb (show i-j ≤ N by omega))
    rw [Nat.add_sub_cancel' hji] at hu'
    have hv' := (hv (i-j)).trans (mul_le_of_le_one_left hS (pow_le_one₀ ht ht'.le))
    rw [dist_comm] at hv'
    have hk' : θ^(j+N-i) * K ≤ K := mul_le_of_le_one_left hK (pow_le_one₀ ht ht'.le)
    have he' : θ^(j+N-i) * E ≤ E := mul_le_of_le_one_left hE' (pow_le_one₀ ht ht'.le)
    linarith [dist_triangle (F^[i-j] v) (F^[i-j] (u j)) (u i)]

end OneSided.SpectrumBridge
