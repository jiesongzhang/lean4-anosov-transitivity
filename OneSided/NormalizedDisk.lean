module

public import OneSided.NormalizedMean

/-!
# Single-disk analysis from normalized leaf charts

The same volume charts supply both the source budget and the fixed
coordinates for the mean inequality. The change of variables, cutoff,
and measurability conditions are discharged here, before any bounds on
the derivative of the disk map enter.
-/

@[expose] public section

open Metric Set Topology MeasureTheory Function Filter
open scoped NNReal ENNReal

namespace OneSided

variable {S Y : Type} [MetricSpace S] [MetricSpace Y] [MeasurableSpace S] [MeasurableSpace Y]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {vol : Measure E} {σ : Measure S} {ν : Measure Y} {s ρ r : ℝ} {d : ℕ}
  {x : S} {g : S → Y}

namespace NormalizedCharts

variable {c : S → OpenPartialHomeomorph E S} {b : Y → OpenPartialHomeomorph E Y}
    (H : NormalizedCharts c vol σ s) (J : NormalizedCharts b vol ν ρ)
    (hr : 0 < r) (hs : r ≤ 2 * s) (hd : Module.finrank ℝ E = d)
    (frame : (Fin d → ℝ) ≃L[ℝ] E) (hc : ContinuousOn g (closedBall x r))
    (T : S → E ≃L[ℝ] E)
    (hT : ∀ u ∈ closedBall x r, HasStrictFDerivAt ((b (g u)).symm ∘ g ∘ c u)
      (T u).toContinuousLinearMap 0)

/-- Smooth disk for the original leaf map in the two systems of charts. -/
noncomputable def disk : SmoothDisk d E x r g :=
  (H.radial x hr hs).disk hd frame (fun y => (b y).symm)
    (fun y => ⟨J.base y,J.centered y⟩) J.local_coord hc T hT

variable [BorelSpace S] [BorelSpace E] [FiniteDimensional ℝ E]

/-- Fixed-vector Borel evaluations suffice for the source frames. -/
theorem disk_measurable (hg : Measurable g)
    (hp : ∀ z, Measurable fun u : closedBall x r => c u.val z)
    (hq : Measurable fun p : Y × Y => (b p.1).symm p.2) :
    Measurable fun u : closedBall x r => (H.disk J hr hs hd frame hc T hT).branchNorm u.val :=
  (H.disk J hr hs hd frame hc T hT).measurable_branch_of_maps
    (H.radial x hr hs).continuous_cut.measurable hg hp hq

end NormalizedCharts

namespace SmoothDisk

variable (P : SmoothDisk d E x r g)
    (H : NormalizedCharts P.src vol σ s)
    (J : NormalizedCharts (fun y => (P.dst y).symm) vol ν ρ)
    [BorelSpace S] [BorelSpace E] [BorelSpace Y] [FiniteDimensional ℝ E]
    [vol.IsAddHaarMeasure] [ProperSpace S]

include H J in
theorem normalized_area : P.AreaFormula σ ν :=
  P.area_of_charts (vol := vol)
    (fun u _ => ⟨H.chart u _,H.base u⟩)
    (fun y _ => ⟨J.chart y _,J.base y⟩)

/-- Uniform cost expressed solely in terms of the frame, Haar measure,
scale, dimension and the two constants in the mean inequality. -/
noncomputable def normalizedCost (vol : Measure E) (ρ A Λ : ℝ) : ℝ :=
  chartEnergyConstant d (31/32) (33/32) ((8/9)^d) ((9/8)^d) A
    (P.budget (volumeCost vol ((9/8)^d) (33/32) d)) Λ ρ

variable [ProperSpace Y] [Nontrivial E]

/-- A constructor for all the estimates of a fixed smooth disk. -/
noncomputable def estimates {A Λ C : ℝ} (sourceSeg : HasSegments S) (targetSeg : HasSegments Y)
    (hs : r ≤ 2 * s) (hr : ρ ≤ 1 / 16)
    (hm : Measurable fun u : closedBall x r => P.branchNorm u.val)
    (hA : 0 ≤ A) (hΛ : 1 ≤ Λ)
    (hp : IsFiniteMeasure (P.energy ν) → (∃ c : ℝ≥0, LipschitzWith c P.cutoff) →
      ∀ y t, 0 < t → t ≤ 2 * ρ →
        (∫ z in ball y t, |P.cutoff z - (⨍ w in ball y t, P.cutoff w ∂ν)| ∂ν) ≤
          ν.real (ball y t) * (A * ((P.energy ν).real (ball y (Λ * t)))^((d : ℝ)⁻¹)))
    (hC : P.normalizedCost vol ρ A Λ ≤ C) : P.Estimates ρ C where
  σ := σ
  ν := ν
  vol := vol
  sourceSeg := sourceSeg
  targetSeg := targetSeg
  srcρ := s
  sm := 31/32
  sL := 33/32
  sa := (8/9)^d
  sb := (9/8)^d
  source := H.volume_charts P.dim
  small := hs
  m := 31/32
  ℓ := 33/32
  a := (8/9)^d
  b := (9/8)^d
  radius := J.radius
  scale := hr
  target := J.volume_charts P.dim
  measurable := hm
  area := P.normalized_area H J
  A := A
  Λ := Λ
  nonneg := hA
  dilation := hΛ
  mean := hp
  constant := hC

end SmoothDisk
end OneSided
