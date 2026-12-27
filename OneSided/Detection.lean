module

public import OneSided.PaperLib

/-!
# Detecting positive distortion suffices

Only the existence of some positive periodic rate matters in the contradiction
argument. The rate of the ergodic component need not be approximated numerically,
and components of zero rate do not need a periodic witness.
-/

@[expose] public section

namespace OneSided

variable {M E : Type} [MetricSpace M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]

namespace Cocycle

variable {g : M → M} (C : Cocycle g E)

/-- The usual periodic approximation hypothesis implies detection. -/
theorem detect_of_approximation (h : C.PeriodicApproximation) :
    DetectsPositiveGaps g C.logDist :=
  (C.spectrumData (C.gapInputs_of_approximation h)).detection

/-- Directly pair the actual rates of periodic returns with the component
theorem. This construction does not assume the existence of periodic points. -/
noncomputable def detectedSpectrum (h : DetectsPositiveGaps g C.logDist) : C.Spectrum where
  lo := C.lowerRate
  hi := C.upperRate
  return_gap p k _ hp := C.return_formula p k hp
  components := C.gap_components
  detection := h

theorem subexp_of_detection [Nonempty M] (h : DetectsPositiveGaps g C.logDist)
    (hp : C.leastPeriodModuli) : Subexp C.envelope := by
  apply (C.detectedSpectrum h).criterion.mp
  intro p k hk hpk
  have hgap := tendsto_nhds_unique (C.return_formula p k hpk)
    (C.zero_return_gap (C.leastPeriodModuli_iff.mp hp) p k hk hpk)
  exact (sub_eq_zero.mp hgap).symm

end Cocycle

variable [ConnectedSpace M] {f : M ≃ₜ M} (C : Cocycle (⇑f) E)

/-- Qualitative periodic detection suffices for mixing. -/
theorem mixing_of_detection (h : DetectsPositiveGaps f C.logDist)
    (geometry : GeometricInputs C) (periodic : C.leastPeriodModuli) : Mixing f :=
  mixing_of_iterated_data f geometry.positive geometry.spectral geometry.leaves
    (C.subexp_of_detection h periodic)

theorem transitive_of_detection (h : DetectsPositiveGaps f C.logDist)
    (geometry : GeometricInputs C) (periodic : C.leastPeriodModuli) : Transitive f :=
  (mixing_of_detection C h geometry periodic).transitive

end OneSided
