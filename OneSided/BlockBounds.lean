module

public import OneSided.JacobianFrames

/-!
# Two elementary ceilings for the same stable derivative

Forward and inverse operator norms grow at most exponentially. Finite
segment distortions have the sharper bound supplied by the envelope.
Only this second bound will be used with the subexponential hypothesis.
-/

@[expose] public section

namespace OneSided.Cocycle.StepCharts

variable {M E : Type} [MetricSpace M] [CompactSpace M] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : M → M} {C : Cocycle f E}
  (h : C.StepCharts)

noncomputable def ceiling (n : ℕ) : ℝ := h.bounds.choose ^ n

variable [Nontrivial E]

theorem norms (n : ℕ) (x : M) :
    LinearSpeed.upper (segment f C.step n x) ≤ h.ceiling n ∧
    LinearSpeed.upper (segment f C.step n x).symm ≤ h.ceiling n := by
  have hb := h.bounds.choose_spec
  unfold ceiling
  induction n with
  | zero =>
    change ‖ContinuousLinearMap.id ℝ E‖ ≤ _ ∧ ‖ContinuousLinearMap.id ℝ E‖ ≤ _
    simp [ContinuousLinearMap.norm_id]
  | succ n ih =>
    let a := segment f C.step n x
    let b := C.step (f^[n] x)
    rw [pow_succ]
    constructor
    · change ‖b.toContinuousLinearMap.comp a.toContinuousLinearMap‖ ≤ _
      rw [mul_comm]
      exact (b.toContinuousLinearMap.opNorm_comp_le _).trans
        (mul_le_mul (hb.2.1 _) ih.1 (norm_nonneg _) hb.1.le)
    · change ‖a.symm.toContinuousLinearMap.comp b.symm.toContinuousLinearMap‖ ≤ _
      exact (a.symm.toContinuousLinearMap.opNorm_comp_le _).trans
        (mul_le_mul ih.2 (hb.2.2 _) (norm_nonneg _) (pow_nonneg hb.1.le _))

theorem block_norms {N : ℕ} {H : ℝ} (hH : h.ceiling N ≤ H) (j : ℕ) (x : M) :
    LinearSpeed.upper (C.block N j x) ≤ H ^ j ∧
    LinearSpeed.upper (C.block N j x).symm ≤ H ^ j := by
  have hu : h.ceiling (N*j) ≤ H^j := by
    rw [ceiling,pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg h.bounds.choose_spec.1.le _) hH _
  exact ⟨(h.norms (N*j) x).1.trans hu,(h.norms (N*j) x).2.trans hu⟩

end OneSided.Cocycle.StepCharts
