module

public import OneSided.BlockMixing
public import OneSided.FromSplitting
public import OneSided.CrossClosing

/-!
# Optional periodic test from block coordinates

The same local data used to construct the leaves now provide exponential
closing for the periodic route. The two-sided measurable splitting and
the regularity of the cocycle comparisons remain separate hypotheses.
-/

@[expose] public section
namespace OneSided.BlockCharts

variable {M S U : Type} [MetricSpace M] [CompactSpace M] [Nonempty M] {g : M ≃ₜ M}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] [Nontrivial S]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
  (B : BlockCharts g S U) (hf : LocallyLipschitz g) (hi : LocallyLipschitz g.symm)
  (J : M → M → S ≃ₗᵢ[ℝ] S)
  (hJ : FiberCocycle.ContinuousInFrames (g := ⇑g) (V := fun _ => S) B.stable J)

/-- The periodic test does not take closing, cyclic shadowing, spectral
decomposition, comparison of exponents with periodic data, or slides as input. -/
theorem zeroRate_of_periodic (m : (B.cocycle J hJ).MeasurableSteps)
    (splits : (B.cocycle J hJ).HasSplittings m) (H : (B.cocycle J hJ).HolderFrames)
    (periodic : (B.cocycle J hJ).leastPeriodModuli) : B.ZeroRate := by
  let C := B.cocycle J hJ
  exact (B.equation11_iff J hJ).mp (C.equation11_iff.mpr (C.subexp_of_detection
    (C.detection_of_splitting m splits H (B.a + B.b).coe_nonneg
      (NNReal.coe_lt_one.mpr B.lt) B.exponential_closing) periodic))

variable [ConnectedSpace M] [Nontrivial M] [MeasurableSpace M] [BorelSpace M]

/-- This uses the same measured slides as the direct derivative criterion. -/
theorem mixing_of_periodic (I : (B.adapted hf hi).pair.Slides (B.cocycle J hJ))
    (m : (B.cocycle J hJ).MeasurableSteps) (splits : (B.cocycle J hJ).HasSplittings m)
    (H : (B.cocycle J hJ).HolderFrames) (periodic : (B.cocycle J hJ).leastPeriodModuli) :
    Mixing g :=
  B.mixing_of_adapted hf hi J hJ I (B.zeroRate_of_periodic J hJ m splits H periodic)

end OneSided.BlockCharts
