module

public import OneSided.BlockDifferential
public import OneSided.BlockPowers
public import OneSided.LocalCriterion

/-!
# Local input for the stable side of the block criterion

The moving frames only have to make one step Hölder. We construct
the cocycle, the adapted power, the differential on the stable
atlas and a common rectangle before introducing any analytic test.
-/

@[expose] public section
open Function Metric Set Filter Topology MeasureTheory
namespace OneSided.BlockCharts

variable {M E V : Type} [MetricSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {f : M ≃ₜ M} {B : BlockCharts f E V}

/-- The ambient metric along horizontal chords is normalized at the
center. The second bundle needs no Hölder condition in this argument. -/
structure Settings (B : BlockCharts f E V) where
  lip : LocallyLipschitz f
  inv : LocallyLipschitz f.symm
  metric : B.HorizontalMetric
  J : M → M → E ≃ₗᵢ[ℝ] E
  α : ℝ
  L : ℝ
  ρ : ℝ
  positive : 0 < α
  nonneg : 0 ≤ L
  radius : 0 < ρ
  holder : ∀ x y, dist x y < ρ →
    ‖(FiberCocycle.inFrames (J x y) (J (f x) (f y)) (B.stable y)).toContinuousLinearMap -
      (FiberCocycle.inFrames (J x x) (J (f x) (f x)) (B.stable x)).toContinuousLinearMap‖ ≤
      L * dist x y ^ α

namespace Settings

variable (D : B.Settings)

theorem regular_of_bound (J : M → M → E ≃ₗᵢ[ℝ] E) {α L ρ : ℝ}
    (ha : 0 < α) (hr : 0 < ρ) (hh : ∀ x y, dist x y < ρ →
      ‖(FiberCocycle.inFrames (J x y) (J (f x) (f y)) (B.stable y)).toContinuousLinearMap -
        (FiberCocycle.inFrames (J x x) (J (f x) (f x)) (B.stable x)).toContinuousLinearMap‖ ≤
      L * dist x y ^ α) :
    FiberCocycle.ContinuousInFrames (g := ⇑f) (V := fun _ => E) B.stable J := by
  intro x
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hd : Tendsto (fun y => dist y x) (𝓝 x) (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp tendsto_id
  have hl : Tendsto (fun y => L * dist y x ^ α) (𝓝 x) (𝓝 0) := by
    simpa only [mul_zero] using (hd.rpow_const_nhds_zero ha).const_mul L
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [hd.eventually_lt_const hr] with y hy
  rw [dist_eq_norm,dist_comm y x]
  exact hh x y ((dist_comm _ _).trans_lt hy)

theorem regular : FiberCocycle.ContinuousInFrames (g := ⇑f) (V := fun _ => E) B.stable D.J :=
  regular_of_bound D.J D.positive D.radius D.holder

variable [FiniteDimensional ℝ E]

abbrev derivative (D : B.Settings) := B.cocycle D.J D.regular

def frames (D : B.Settings) : D.derivative.StepCharts where
  J := D.J
  α := D.α
  L := D.L
  ρ := D.ρ
  positive := D.positive
  nonneg := D.nonneg
  radius := D.radius
  holder := D.holder

variable [CompactSpace M] [FiniteDimensional ℝ V]

noncomputable abbrev iterate (D : B.Settings) := B.adapted D.lip D.inv
noncomputable abbrev A (D : B.Settings) := D.iterate.pair.forward
noncomputable abbrev U (D : B.Settings) := D.iterate.pair.backward

noncomputable def rect (D : B.Settings) : LocalRectangle D.A D.U :=
  (LocalRectangle.exists_small D.A D.U D.iterate.pair.fixed.shadowing zero_lt_one).choose

/-- The stable differential is derived on the very same intrinsic
leaf metric that is used in the analytic argument. -/
noncomputable def scales (D : B.Settings) {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) (cost : ℝ) :
    DiskScales D.derivative D.A D.U where
  rect := D.rect
  frames := D.frames
  lip := D.lip
  diff := B.leafDifferential D.metric D.iterate.positive D.A D.J D.regular
  ρ := ρ
  ε := ε
  ρ_pos := hρ
  ε_pos := hε
  cost := cost

end Settings
end OneSided.BlockCharts
