module

public import OneSided.DiskEstimates

/-!
# Transitivity from local disk estimates

The remaining hypotheses concern individual disks. In particular no
transport of a first-contact disk, no path of holonomies and no uniform
estimate on all of its prefixes are assumed.
-/

@[expose] public section
open Function Metric Set
namespace OneSided

variable {M E : Type} [MetricSpace M] [CompactSpace M] [ConnectedSpace M] [Nontrivial M]
  [MeasurableSpace M] [BorelSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] {f : M ≃ₜ M} {N : ℕ}
  {A : PathAtlas (power f N)} {U : PathAtlas (power f N).symm}

/-- The charts and the analytic input refer to the same measured disks. -/
structure DiskSystem (C : Cocycle (⇑f) E) (A : PathAtlas (power f N))
    (U : PathAtlas (power f N).symm) (hb : FixedScale A.toOrbitRates U.toOrbitRates) where
  charts : ∀ P : Repeller (power f N), MeasuredCharts A U P
  estimates : ∀ P, DiskEstimates C A U P ((charts P).toCharts C hb)

namespace DiskSystem

variable {C : Cocycle (⇑f) E} {hb : FixedScale A.toOrbitRates U.toOrbitRates}
  (S : DiskSystem C A U hb)

/-- The radius is fixed by the disk analysis. The center arc is chosen
by the intrinsic segment theorem on the opposite leaf. -/
noncomputable def slides (S : DiskSystem C A U hb) : MeasuredSlides C A U hb where
  charts := S.charts
  r₀ P := min 1 ((S.charts P).ρ₀ / 2)
  positive P := lt_min zero_lt_one (half_pos (S.charts P).clearance_pos)
  along := by
    intro P y _ p _ hyp R hR hin ht
    obtain ⟨c⟩ := CenterArc.exists_of_asymptotic U hyp
    exact ⟨(S.estimates P).transport (A.paired U hb.shadowing) c hR.2 hin ht⟩

theorem transitive (S : DiskSystem C A U hb) (h : C.Equation11) : Transitive f :=
  transitive_of_measured_charts C hb S.slides h

end DiskSystem
end OneSided
