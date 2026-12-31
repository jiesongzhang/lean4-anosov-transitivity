module

public import OneSided.SpectrumBridgeSourceBlock

/-!
# Global shadowing from one-sided estimates on the product cover

For every fixed jump bound, the almost-linear stable bound allows the
same block length at every step. The other leg only requires a bound
on pairs at bounded distance. Properness upgrades finite tracing to a
complete orbit by a compact intersection.
-/

@[expose] public section
open Function Dynamics Metric Set
namespace OneSided.SpectrumBridge

variable {X : Type*} [MetricSpace X] (F : X ≃ₜ X)

theorem finite_block_shadow {θ B S K E : ℝ} {N : ℕ}
    (ht : 0 ≤ θ) (ht' : θ < 1) (hb : 1 ≤ B)
    (hN : 1 ≤ N) (hS : 0 ≤ S) (hK : 0 ≤ K) (hE : E = K / (1-θ))
    (hr : θ^N * S ≤ B^N)
    (ha : ∀ x y : X, 1 + dist x y ≤ 2*B^N → ∃ z,
      (∀ n : ℕ, dist (F^[n] y) (F^[n] z) ≤ θ^n * S) ∧
      ∀ n : ℕ, dist (F.symm^[n] x) (F.symm^[n] z) ≤ θ^n * K)
    (u : ℕ → X) (hu : ∀ j m, 1 + dist (F^[m] (u j)) (u (j+m)) ≤ B^m)
    (l : ℕ) :
    ∃ v, (∀ n : ℕ, dist (F^[n] (u (N*l))) (F^[n] v) ≤ θ^n * S) ∧
      ∀ i ≤ N*l, dist (F.symm^[N*l-i] v) (u i) + θ^(N*l-i) * E ≤ S+B^N+K+E := by
  induction l with
  | zero =>
    rw [Nat.mul_zero]
    refine ⟨u 0,fun n => by rw [dist_self]; positivity,?_⟩
    intro i hi
    have : 0 ≤ B^N := pow_nonneg (zero_le_one.trans hb) N
    simp only [Nat.eq_zero_of_le_zero hi,Nat.sub_self,iterate_zero_apply,dist_self,
      pow_zero,one_mul]
    linarith
  | succ l ih =>
    rw [Nat.mul_succ]
    obtain ⟨v,hv,hp⟩ := ih
    have hc : 1 + dist (F^[N] v) (u (N*l+N)) ≤ 2*B^N := by
      have h := (hv N).trans hr
      rw [dist_comm] at h
      linarith [dist_triangle (F^[N] v) (F^[N] (u (N*l))) (u (N*l+N)),hu (N*l) N]
    obtain ⟨z,hz,hq⟩ := ha _ _ hc
    exact ⟨z,hz,block_advance F ht ht' hb hN hS hK hE u hu _ v z hv hp hq⟩

theorem complete_of_finite [ProperSpace X] (u : ℤ → X) {M : ℝ}
    (h : ∀ k : ℕ, ∃ J : ℕ, 2*k ≤ J ∧ ∃ v : X,
      ∀ i ≤ J, dist (F.symm^[J-i] v) (u ((i:ℤ)-k)) ≤ M) :
    ∃ z, ∀ n : ℤ, dist ((F^n) z) (u n) ≤ M := by
  let T (i : ℤ) := {z : X | dist ((F^i) z) (u i) ≤ M}
  have hc (i) : IsClosed (T i) :=
    isClosed_le ((F^i).continuous.dist continuous_const) continuous_const
  have hf (s : Finset ℤ) : (closedBall (u 0) M ∩ ⋂ i ∈ s, T i).Nonempty := by
    let k := s.sup Int.natAbs
    obtain ⟨J,hJ,v,hv⟩ := h k
    let z := (F^((k:ℤ)-J)) v
    have hz (n : ℤ) (hn : n.natAbs ≤ k) : dist ((F^n) z) (u n) ≤ M := by
      let i := (n+k).toNat
      have hi : i ≤ J := by unfold i; omega
      have e : (i:ℤ)-k = n := by unfold i; omega
      have he : n+((k:ℤ)-J) = -((J-i:ℕ):ℤ) := by omega
      have hp := hv i hi
      rw [e] at hp
      unfold z
      rw [← homeomorph_zpow_add_apply,he,← homeomorph_symm_zpow_apply,
        homeomorph_zpow_natCast_eq_iterate]
      exact hp
    exact ⟨z,mem_closedBall.mpr (by simpa using hz 0 (by simp)),
      mem_iInter₂.mpr (fun i hi => hz i (Finset.le_sup (f := Int.natAbs) hi))⟩
  obtain ⟨z,_,hz⟩ := (isCompact_closedBall (u 0) M).inter_iInter_nonempty T hc hf
  exact ⟨z,mem_iInter.mp hz⟩


/-- Global shadowing for unbounded pseudo-orbits, using one almost-linear
leg and only a qualitative coarse bound for the other leg. -/
theorem source_shadow [ProperSpace X]
    (hf : ∃ H : ℝ, 1 ≤ H ∧ ∀ x y, dist (F x) (F y) ≤ H * (1 + dist x y))
    (stable : ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ ε : ℝ, 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, ∃ K : ℝ, ∀ x y, dist x y ≤ R → ∃ z,
        (∀ n : ℕ, dist (F^[n] y) (F^[n] z) ≤ θ^n * (C * (1+dist x y)^(1+ε))) ∧
        ∀ n : ℕ, dist (F.symm^[n] x) (F.symm^[n] z) ≤ θ^n * K) :
    GlobalShadow F := by
  intro R
  obtain ⟨H,hH,hf'⟩ := hf
  obtain ⟨θ,ht,ht',ha⟩ := stable
  let B := H + 1 + |R|
  have hb : 1 ≤ B := by unfold B; linarith [abs_nonneg R]
  have hb' := zero_lt_one.trans_le hb
  obtain ⟨ε,he,h⟩ := source_scale ht ht' hb
  obtain ⟨C,hC,hc⟩ := ha ε he
  obtain ⟨N,hN,hr⟩ := h C hC
  let S := C * (2 * B^N) ^ (1+ε)
  have hS : 0 ≤ S := by unfold S; positivity
  obtain ⟨K,hk⟩ := hc (2*B^N)
  let E := |K|/(1-θ)
  have hE : 0 ≤ E := div_nonneg (abs_nonneg _) (by linarith)
  have hs (x y : X) (hd : 1+dist x y ≤ 2*B^N) :
      ∃ z, (∀ n : ℕ, dist (F^[n] y) (F^[n] z) ≤ θ^n * S) ∧
        ∀ n : ℕ, dist (F.symm^[n] x) (F.symm^[n] z) ≤ θ^n * |K| := by
    obtain ⟨z,hz,hz'⟩ := hk x y (by linarith)
    refine ⟨z,fun n => (hz n).trans ?_,fun n => (hz' n).trans ?_⟩
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) hd (by positivity)) hC.le) (by positivity)
    · exact mul_le_mul_of_nonneg_left (le_abs_self K) (by positivity)
  refine ⟨S+B^N+|K|+E,fun u hu => complete_of_finite F u ?_⟩
  intro k
  let w (i : ℕ) := u ((i:ℤ)-k)
  have hw (j : ℕ) : dist (F (w j)) (w (j+1)) ≤ R := by
    unfold w
    rw [show ((j+1:ℕ):ℤ)-k = (j:ℤ)-k+1 by omega]
    exact hu _
  obtain ⟨v,_,hv⟩ := finite_block_shadow F ht ht' hb hN hS (abs_nonneg K)
    (show E = _ from rfl) hr hs w (source_growth F hH hf' w hw) (2*k)
  refine ⟨N*(2*k),Nat.le_mul_of_pos_left _ hN,v,fun i hi => ?_⟩
  exact (le_add_of_nonneg_right (mul_nonneg (pow_nonneg ht _) hE)).trans (hv i hi)

end OneSided.SpectrumBridge
