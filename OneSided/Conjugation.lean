module

public import OneSided.RateSplit
public import OneSided.Adjoint

/-!
# Distortion as the norm of a measurable product

The two generators on the endomorphism space have the same pointwise
norm. The scalar distortion envelope therefore bounds both, even when
the individual steps and their inverses have no common norm bound.
-/

@[expose] public section

namespace OneSided.Cocycle

variable {M E : Type} [MetricSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Borel measurability of the step and its inverse in the chosen frames. -/
structure MeasurableSteps {g : M → M} (C : Cocycle g E) : Prop where
  forward :
    letI := borel M
    Measurable fun x => (C.step x).toContinuousLinearMap
  inverse :
    letI := borel M
    Measurable fun x => (C.step x).symm.toContinuousLinearMap

omit [MetricSpace M] in
private theorem first_segment {g : M → M} (F : M → E ≃L[ℝ] E) (x : M) :
    segment g F 1 x = F x := by
  ext v
  rfl

variable [CompactSpace M] {g : M ≃ₜ M} (C : Cocycle (⇑g) E)

theorem step_distortion_le (x : M) : distortion (C.step x) ≤ C.envelope 1 := by
  simpa only [first_segment] using C.dist_le_envelope x (show 1 ≤ 1 from le_rfl)

variable [MeasurableSpace M] [BorelSpace M] [Nonempty M] [Nontrivial E]
  [FiniteDimensional ℝ E]

/-- The induced invertible measurable system on bounded endomorphisms. -/
noncomputable def conjugation (h : C.MeasurableSteps) : LinearData g (E →L[ℝ] E) where
  F x := adOp (C.step x)
  I x := adOp (C.step x).symm
  left x := adOp_left (C.step x)
  right x := adOp_right (C.step x)
  forward_meas := by
    exact measurable_adOp (F := C.step)
      (h.forward.mono OpensMeasurableSpace.borel_le le_rfl)
      (h.inverse.mono OpensMeasurableSpace.borel_le le_rfl)
  inverse_meas := by
    exact measurable_adOp (F := fun x => (C.step x).symm)
      (h.inverse.mono OpensMeasurableSpace.borel_le le_rfl)
      (h.forward.mono OpensMeasurableSpace.borel_le le_rfl)
  H := C.envelope 1
  hH := C.envelope_lower 1
  forward_bound x Z := by
    exact (norm_Ad_le (C.step x) Z).trans
      (mul_le_mul_of_nonneg_right (C.step_distortion_le x) (norm_nonneg Z))
  inverse_bound x Z := by
    have hi : distortion (C.step x).symm = distortion (C.step x) := mul_comm _ _
    exact (norm_Ad_le (C.step x).symm Z).trans
      (mul_le_mul_of_nonneg_right (hi.le.trans (C.step_distortion_le x)) (norm_nonneg Z))

theorem conjugation_apply (h : C.MeasurableSteps) (x : M) (Z : E →L[ℝ] E) :
    (C.conjugation h).F x Z = Ad (C.step x) Z := rfl

theorem conjugation_inverse_apply (h : C.MeasurableSteps) (x : M) (Z : E →L[ℝ] E) :
    (C.conjugation h).I x Z = Ad (C.step x).symm Z := rfl

/-- The recursion in `travel` removes the first step. Split the original
segment at time one to identify the two product conventions. -/
theorem conjugation_travel (h : C.MeasurableSteps) (n : ℕ) (x : M) :
    travel g (C.conjugation h).F n x = adOp (segment g C.step n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [travel, ih, Nat.add_comm n 1, segment_add, first_segment]
    rfl

theorem conjugation_log (h : C.MeasurableSteps) (n : ℕ) (x : M) :
    Real.log ‖travel g (C.conjugation h).F n x‖ = C.logDist n x := by
  rw [C.conjugation_travel h, adOp_norm]
  rfl

end OneSided.Cocycle
