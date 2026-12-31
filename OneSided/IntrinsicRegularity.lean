module

public import OneSided.JacobianFrames
public import OneSided.IntrinsicLift

/-!
# A one-step constructor for the analytic disk profile

All matrix estimates concern the original generator in local isometric
frames. The constant for the chosen power is obtained before fixing the
radius and the comparison constants for the measured disks.
-/

@[expose] public section

open Function Set
open scoped NNReal
namespace OneSided

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MetricSpace M] {f : M ≃ₜ M} {C : Cocycle (⇑f) E}

namespace Cocycle

theorem blockJac_sum (C : Cocycle (⇑f) E) (N : ℕ) (x : M) :
    C.blockJac N x = ∑ i ∈ Finset.range N, LinearSpeed.logJac (C.step (f^[i] x)) := by
  rw [blockJac,block,Nat.mul_one]
  induction N with
  | zero =>
    rw [segment,Finset.sum_range_zero,LinearSpeed.logJac]
    change Real.log |LinearMap.det (LinearMap.id : E →ₗ[ℝ] E)| / _ = 0
    rw [LinearMap.det_id, abs_one, Real.log_one, zero_div]
  | succ n ih => rw [segment,LinearSpeed.logJac_trans,ih,Finset.sum_range_succ]

variable [CompactSpace M] [Nontrivial E] [FiniteDimensional ℝ E]

/-- A finite geometric sum accounts for the intervening iterates of
the ambient points. There is no estimate on the unstable distortion. -/
theorem StepCharts.block_holder (H : C.StepCharts) (hf : LocallyLipschitz f) (N : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x y, |C.blockJac N x - C.blockJac N y| ≤ K * dist x y ^ H.α := by
  obtain ⟨K,hK,h⟩ := H.jacobian_holder
  obtain ⟨L,hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    isCompact_univ hf.locallyLipschitzOn
  refine ⟨∑ i ∈ Finset.range N, K * ((L : ℝ) ^ (i : ℕ)) ^ H.α,
    Finset.sum_nonneg (fun i _ => mul_nonneg hK
      (Real.rpow_nonneg (pow_nonneg L.coe_nonneg i) _)),fun x y => ?_⟩
  rw [blockJac_sum,blockJac_sum,← Finset.sum_sub_distrib,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i _ => (h _ _).trans ?_
  have hd := ((lipschitzOnWith_univ.mp hL).iterate i).dist_le_mul x y
  rw [NNReal.coe_pow] at hd
  rw [mul_assoc,← Real.mul_rpow (pow_nonneg L.coe_nonneg _) dist_nonneg]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hd H.positive.le) hK

/-- A possible coefficient for the whole block. It is independent of
the larger plaque radius and of the transported disk. -/
noncomputable def StepCharts.blockConstant (H : C.StepCharts)
    (hf : LocallyLipschitz f) (N : ℕ) : ℝ :=
  (H.block_holder hf N).choose

end Cocycle

variable [CompactSpace M] [Nontrivial E] [FiniteDimensional ℝ E]
  {N d : ℕ} {A : PathAtlas (power f N)} {D : ℕ → ℝ} {G : Charts d D} {B : G.Distortion}

/-- Local Hölder control of the original matrices supplies both the
continuity of the forward speeds and the scalar Hölder condition. -/
noncomputable def IntrinsicProfile.of_step_charts
    (H : C.StepCharts) (hf : LocallyLipschitz f)
    (differential : LeafDifferential A C) (expansion : A.H ≤ G.H)
    (envelope : ∀ j, C.envelope (N*j) ≤ D j)
    (R : ℝ) (gap : 2 * (G.H * G.ρ₀) < R)
    (radius : ∀ n, Real.exp (B.L / (1 - B.q)) * G.δ n < R)
    (constant : H.blockConstant hf N * R ^ H.α ≤ B.L)
    (rate : A.θ ^ H.α ≤ B.q) : IntrinsicProfile A C B where
  differential := differential
  norm_cont := H.norm_cont N
  expansion := expansion
  envelope := envelope
  R := R
  gap_margin := gap
  radius_margin := radius
  K := H.blockConstant hf N
  α := H.α
  nonneg := (H.block_holder hf N).choose_spec.1
  positive := H.positive
  constant := constant
  rate := rate
  holder _ p q _ := ((H.block_holder hf N).choose_spec.2 p.pt q.pt).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg (p.ambient_le q) H.positive.le)
      (H.block_holder hf N).choose_spec.1)

end OneSided
