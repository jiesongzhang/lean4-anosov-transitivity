module

public import OneSided.BlockAtlas
public import OneSided.BlockDerivative
public import OneSided.MeasuredCharts

/-!
# Transitivity with the stable derivative of the coordinate dynamics

The charts supply both atlases, the intersections and the stable cocycle.
The geometric measure and first-contact transport hypotheses are still
required on these specific atlases. This file does not use mixing.
-/

@[expose] public section
namespace OneSided

variable {M S U : Type} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
  [Nontrivial M] [MeasurableSpace M] [BorelSpace M] {g f : M ≃ₜ M} {N : ℕ}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S] [Nontrivial S]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]

/-- Measured slides on the two constructed atlases of the chosen iterate. -/
abbrev AtlasPair.Slides (L : AtlasPair (power f N)) (C : Cocycle (⇑f) S) :=
  MeasuredSlides (N := N) C L.forward L.backward L.fixed

namespace BlockCharts

variable (B : BlockCharts g S U)
  (hf : LocallyLipschitz g) (hi : LocallyLipschitz g.symm) (gap : B.Gap)
  (J : M → M → S ≃ₗᵢ[ℝ] S)
  (hJ : FiberCocycle.ContinuousInFrames (g := ⇑g) (V := fun _ => S) B.stable J)

/-- The data on a single step of the map whose derivatives occur in (1.1). -/
abbrev Slides (B : BlockCharts g S U)
    (hf : LocallyLipschitz g) (hi : LocallyLipschitz g.symm) (gap : B.Gap)
    (J : M → M → S ≃ₗᵢ[ℝ] S)
    (hJ : FiberCocycle.ContinuousInFrames (g := ⇑g) (V := fun _ => S) B.stable J) :=
  AtlasPair.Slides (f := g) (N := 1) (B.pair hf hi gap) (B.cocycle J hJ)

/-- The horizontal derivative of the actual coordinate iterate appears in
the hypothesis. There is no separate leaf, bracket, shadowing or rate input. -/
theorem transitive (I : B.Slides hf hi gap J hJ) (h : B.ZeroRate) : Transitive g :=
  transitive_of_measured_charts (f := g) (N := 1) (B.cocycle J hJ)
    (B.pair hf hi gap).fixed I ((B.equation11_iff J hJ).mpr h)

end BlockCharts

/-- Also keep the original time scale of (1.1) when the charts are for a power. -/
theorem transitive_of_block_charts (C : Cocycle (⇑f) S) (B : BlockCharts (power f N) S U)
    (hf : LocallyLipschitz (power f N)) (hi : LocallyLipschitz (power f N).symm)
    (gap : B.Gap) (I : (B.pair hf hi gap).Slides C) (h : C.Equation11) : Transitive f :=
  transitive_of_measured_charts C (B.pair hf hi gap).fixed I h

end OneSided
