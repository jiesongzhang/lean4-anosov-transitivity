module

public import OneSided.DirectMixing
public import OneSided.MeasuredCharts

/-! # Direct mixing for the measured graph construction -/

@[expose] public section

namespace OneSided

variable {M E : Type} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
  [Nontrivial M] [MeasurableSpace M] [BorelSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] [FiniteDimensional ℝ E]
  {f : M ≃ₜ M} {N : ℕ}

/-- The geometric data are precisely those of the measured transitivity
criterion for the positive iterate. No spectral decomposition is assumed. -/
theorem mixing_of_measured_graphs (C : Cocycle (⇑f) E) (hN : 0 < N)
    (R : OrbitRates (power f N)) (V : OrbitRates (power f N).symm)
    (S : LocalGraphBoxes (power f N) R.γ) (T : LocalGraphBoxes (power f N).symm V.γ)
    (hB : FixedScale R V) (I : MeasuredSlides C (R.ofGraphs S) (V.ofGraphs T) hB)
    (h : C.Equation11) : Mixing f :=
  mixing_of_zero_rate C hN (I.inputs C hB).geometry h

end OneSided
