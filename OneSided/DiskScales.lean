module

public import OneSided.ActualDisks
public import OneSided.IntrinsicRegularity
public import OneSided.BlockBounds

/-!
# Uniform choices for the rescaling argument

The comparison radius for the Jacobian is one. We first enlarge the
growth ceiling, then choose the basin clearance and the shrinking sequence
of source radii. None of these choices depends on a slide, a path, a
pullback time, or a repeller.
-/

@[expose] public section
open Function Metric Set MeasureTheory
namespace OneSided

variable {M E : Type} [MetricSpace M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Nontrivial E] [FiniteDimensional ℝ E] {f : M ≃ₜ M} {N : ℕ}
  {A : PathAtlas (power f N)} {U : PathAtlas (power f N).symm} {C : Cocycle (⇑f) E}

/-- Uniform geometric data, together with the radius and constants
available for the local smooth analysis. -/
structure DiskScales (C : Cocycle (⇑f) E) (A : PathAtlas (power f N))
    (U : PathAtlas (power f N).symm) where
  rect : LocalRectangle A U
  frames : C.StepCharts
  lip : LocallyLipschitz f
  diff : LeafDifferential A C
  ρ : ℝ
  ε : ℝ
  ρ_pos : 0 < ρ
  ε_pos : 0 < ε
  cost : ℝ

namespace DiskScales

variable (S : DiskScales C A U)

noncomputable def growth : ℝ := S.frames.ceiling N
noncomputable def H : ℝ := max (max S.growth (max A.H U.H)) (C.envelope N)
noncomputable def L : ℝ := S.frames.blockConstant S.lip N
noncomputable def q : ℝ := A.θ ^ S.frames.α
noncomputable def factor : ℝ := Real.exp (S.L / (1 - S.q))
noncomputable def margin : ℝ := min (1 / (4 * S.H)) S.ρ
noncomputable def budget : ℝ := max S.cost (max (1 + 1/S.rect.stepSize) (S.H*S.margin*S.factor))
noncomputable def δ (n : ℕ) : ℝ :=
  min (min (1 / ((n : ℝ)+1)) 1) (A.window/2) / (2*S.factor)

omit [Nontrivial E] in
theorem A_le : A.H ≤ S.H :=
  (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))

omit [Nontrivial E] in
theorem U_le : U.H ≤ S.H :=
  (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))

omit [Nontrivial E] in
theorem H_pos : 0 < S.H := zero_lt_one.trans_le (A.H_ge.trans S.A_le)
theorem factor_pos : 0 < S.factor := Real.exp_pos _
omit [Nontrivial E] in
theorem margin_pos : 0 < S.margin := lt_min (one_div_pos.mpr (mul_pos (by norm_num) S.H_pos)) S.ρ_pos

omit [Nontrivial E] in
theorem margin_small : 2 * (S.H * S.margin) < 1 := by
  have hp := S.H_pos
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (min_le_left (1 / (4 * S.H)) S.ρ) hp.le) (by norm_num : (0:ℝ) ≤ 2))
  field_simp
  norm_num

theorem δ_pos (n : ℕ) : 0 < S.δ n := by
  have h := A.window_pos
  have h' := S.factor_pos
  unfold δ
  positivity

theorem δ_lt (n : ℕ) :
    S.factor * S.δ n < min (min (1/((n : ℝ)+1)) 1) (A.window/2) := by
  let t := min (min (1/((n : ℝ)+1)) 1) (A.window/2)
  have ht : 0 < t := by
    have h := A.window_pos
    unfold t
    positivity
  have hp := S.factor_pos
  change S.factor * (t / (2*S.factor)) < t
  rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
  nlinarith only [mul_pos hp ht]

theorem δ_width (n : ℕ) : S.factor * S.δ n < 1/((n : ℝ)+1) :=
  (S.δ_lt n).trans_le ((min_le_left _ _).trans (min_le_left _ _))

theorem δ_window (n : ℕ) : S.factor * S.δ n ≤ A.window/2 :=
  ((S.δ_lt n).trans_le (min_le_right _ _)).le

theorem δ_unit (n : ℕ) : S.factor * S.δ n < 1 :=
  (S.δ_lt n).trans_le ((min_le_left _ _).trans (min_le_right _ _))

variable [MeasurableSpace M] [BorelSpace M]

/-- The volume input is the one constructed from the actual disks. -/
noncomputable def measured (S : DiskScales C A U)
    (hb : FixedScale A.toOrbitRates U.toOrbitRates)
    {μ : Measure M} (D : DiskMeasure A μ) (J : LocalHolonomy A U μ)
    (P : Repeller (power f N)) : MeasuredCharts A U P where
  α := ActualDisk A U P S.margin
  patch := ActualDisk.patch
  small := ActualDisk.Small
  ρ := S.ρ
  radius_pos := S.ρ_pos
  μ := μ
  volume := (ActualDisk.family hb.shadowing S.margin_pos S.ρ_pos).volume hb.shadowing D J
  H := max S.growth (max A.H U.H)
  K := S.budget
  ρ₀ := S.margin
  clearance_pos := S.margin_pos
  δ := S.δ
  delta_pos := S.δ_pos
  tail := A.window/2
  tail_pos := half_pos A.window_pos

variable [ConnectedSpace M] [Nontrivial M]
  (hb : FixedScale A.toOrbitRates U.toOrbitRates) {μ : Measure M}
  (D : DiskMeasure A μ) (J : LocalHolonomy A U μ) (P : Repeller (power f N))

noncomputable abbrev charts (S : DiskScales C A U)
    (hb : FixedScale A.toOrbitRates U.toOrbitRates)
    {μ : Measure M} (D : DiskMeasure A μ) (J : LocalHolonomy A U μ)
    (P : Repeller (power f N)) :=
  (S.measured hb D J P).toCharts C hb

noncomputable def jacobian (S : DiskScales C A U)
    (hb : FixedScale A.toOrbitRates U.toOrbitRates)
    {μ : Measure M} (D : DiskMeasure A μ) (J : LocalHolonomy A U μ)
    (P : Repeller (power f N)) : (S.charts hb D J P).Distortion where
  L := S.L
  q := S.q
  nonneg := (S.frames.block_holder S.lip N).choose_spec.1
  rate := Real.rpow_nonneg A.nonneg _
  contracting := Real.rpow_lt_one A.nonneg A.lt S.frames.positive
  comparison := show S.H * S.margin * S.factor ≤ max 1 S.budget from
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))

noncomputable def profile (S : DiskScales C A U)
    (hb : FixedScale A.toOrbitRates U.toOrbitRates)
    {μ : Measure M} (D : DiskMeasure A μ) (J : LocalHolonomy A U μ)
    (P : Repeller (power f N)) : IntrinsicProfile A C (S.jacobian hb D J P) :=
  IntrinsicProfile.of_step_charts S.frames S.lip S.diff S.A_le (fun _ => le_rfl)
    1 S.margin_small S.δ_unit (by rw [Real.one_rpow,mul_one]; exact le_rfl) le_rfl

end DiskScales
end OneSided
