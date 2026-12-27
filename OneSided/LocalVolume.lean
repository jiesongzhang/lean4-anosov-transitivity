module

public import SmoothDynamics.BallVolume
public import OneSided.Energy

/-!
# Local volume doubling for intrinsic leaves

The leaf may have infinite total volume. At each center only one chart is
needed, on a fixed-radius ball. Lower and upper measure comparisons in that
chart give two-sided power bounds on all smaller balls. This supplies the
volume hypotheses of the critical energy argument. The local mean
Poincaré inequality remains an independent analytic input.
-/

@[expose] public section

open Metric MeasureTheory Set
open scoped NNReal ENNReal

namespace OneSided

variable {Y : Type*} [MetricSpace Y] [mY : MeasurableSpace Y] [BorelSpace Y]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {ν μ : Measure Y} {vol : Measure E} [vol.IsAddHaarMeasure]
  {m L a b : ℝ≥0} {ρ : ℝ}

/-- The chart is only used on the intrinsic ball of radius 4ρ. The
pushforward must dominate Haar measure only on the smaller coordinate ball.
The lower metric bound compares each point to the center. -/
structure LeafVolumeCharts (ν : Measure Y) (vol : Measure E) (ρ : ℝ)
    (m L a b : ℝ≥0) : Prop where
  coLip : 0 < (m : ℝ)
  density : 0 < (a : ℝ)
  charts : ∀ x : Y, ∃ φ : Y → E,
    LipschitzOnWith L φ (ball x (4 * ρ)) ∧
    (∀ y ∈ ball x (4 * ρ), m * dist y x ≤ dist (φ y) (φ x)) ∧
    (a : ℝ≥0∞) • vol.restrict (ball (φ x) (m * (4 * ρ))) ≤
      (ν.restrict (ball x (4 * ρ))).map φ ∧
    (ν.restrict (ball x (4 * ρ))).map φ ≤ (b : ℝ≥0∞) • vol

namespace LeafVolumeCharts

omit [BorelSpace Y] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [vol.IsAddHaarMeasure] in
/-- Chart volume given by a density on a region containing the inner ball.
Neither this region nor the density needs to be chosen uniformly in x. -/
theorem of_density (hm : 0 < (m : ℝ)) (ha : 0 < (a : ℝ))
    (hc : ∀ x : Y, ∃ (φ : Y → E) (T : Set E) (w : E → ℝ≥0∞),
      LipschitzOnWith L φ (ball x (4 * ρ)) ∧
      (∀ y ∈ ball x (4 * ρ), m * dist y x ≤ dist (φ y) (φ x)) ∧
      ball (φ x) (m * (4 * ρ)) ⊆ T ∧
      (ν.restrict (ball x (4 * ρ))).map φ = (vol.restrict T).withDensity w ∧
      (∀ᵐ z ∂vol.restrict T, (a : ℝ≥0∞) ≤ w z) ∧
      (∀ᵐ z ∂vol.restrict T, w z ≤ (b : ℝ≥0∞))) :
    LeafVolumeCharts ν vol ρ m L a b := by
  refine ⟨hm,ha,?_⟩
  intro x
  obtain ⟨φ,T,w,hφ,hlo,hs,hmap,hw,hw'⟩ := hc x
  refine ⟨φ,hφ,hlo,?_,?_⟩
  · rw [hmap]
    apply le_trans (b := (a : ℝ≥0∞) • vol.restrict T)
    · intro s
      exact mul_le_mul_right (Measure.restrict_mono hs le_rfl s) _
    · rw [← withDensity_const]
      exact withDensity_mono hw
  · apply (SmoothDynamics.BallVolume.map_le_of_density hmap hw').trans
    intro s
    exact mul_le_mul_right (Measure.restrict_le_self s) _

variable (h : LeafVolumeCharts ν vol ρ m L a b)

include h

/-- An upper bound on the chart image gives genuine finite mass, before
passing to real-valued measures. -/
theorem finite (x : Y) {r : ℝ} (hr : 0 < r) (hs : r ≤ 4 * ρ) :
    ν (ball x r) ≠ ∞ := by
  obtain ⟨φ,hφ,_,_,hu⟩ := h.charts x
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  let U := ball x (4 * ρ)
  let B := closedBall (φ x) (L * r)
  have hx : x ∈ U := mem_ball_self (lt_of_lt_of_le hr hs)
  have hsub : ball x r ⊆ φ ⁻¹' B ∩ U := by
    intro y hy
    have hy' : y ∈ U := ball_subset_ball hs hy
    exact ⟨mem_closedBall.mpr ((hφ.dist_le_mul _ hy' _ hx).trans
      (mul_le_mul_of_nonneg_left (mem_ball.mp hy).le L.coe_nonneg)),hy'⟩
  have hbound : ν (ball x r) ≤ (b : ℝ≥0∞) * vol B := by
    apply (measure_mono hsub).trans
    rw [← Measure.restrict_apply' (show MeasurableSet U from measurableSet_ball),
      ← Measure.map_apply_of_aemeasurable (hφ.continuousOn.aemeasurable measurableSet_ball)
        (show MeasurableSet B from measurableSet_closedBall)]
    exact hu B
  exact ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top measure_closedBall_lt_top.ne) hbound

/-- The upper bound is valid for balls centered anywhere in the leaf. -/
theorem upper (x : Y) {r : ℝ} (hr : 0 < r) (hs : r ≤ 4 * ρ) :
    ν.real (ball x r) ≤ (b : ℝ) * vol.real (ball 0 1) *
      (2 * (L : ℝ)) ^ Module.finrank ℝ E * r ^ Module.finrank ℝ E := by
  obtain ⟨φ,hφ,_,_,hu⟩ := h.charts x
  have H := SmoothDynamics.BallVolume.chart_bound measurableSet_ball hφ hu x hr
  rwa [inter_eq_self_of_subset_left (ball_subset_ball hs), Real.rpow_natCast] at H

/-- A central Euclidean ball pulls back inside the intrinsic ball. -/
theorem lower (x : Y) {r : ℝ} (hr : 0 < r) (hs : r ≤ 4 * ρ) :
    (a : ℝ) * vol.real (ball 0 1) * (m : ℝ) ^ Module.finrank ℝ E *
      r ^ Module.finrank ℝ E ≤ ν.real (ball x r) := by
  obtain ⟨φ,hφ,hle,hl,_⟩ := h.charts x
  have hm := h.coLip
  let B := ball (φ x) (m * r)
  have hsub : B ⊆ ball (φ x) (m * (4 * ρ)) :=
    ball_subset_ball (mul_le_mul_of_nonneg_left hs hm.le)
  have hpre : φ ⁻¹' B ∩ ball x (4 * ρ) ⊆ ball x r := by
    rintro y ⟨hy,hy'⟩
    exact mem_ball.mpr (lt_of_mul_lt_mul_left
      ((hle _ hy').trans_lt (mem_ball.mp hy)) hm.le)
  have hbound : (a : ℝ≥0∞) * vol B ≤ ν (ball x r) := by
    have H := hl B
    rw [smul_apply, smul_eq_mul,
      Measure.restrict_apply (show MeasurableSet B from measurableSet_ball),
      inter_eq_self_of_subset_left hsub,
      Measure.map_apply_of_aemeasurable (hφ.continuousOn.aemeasurable measurableSet_ball)
        (show MeasurableSet B from measurableSet_ball),
      Measure.restrict_apply' measurableSet_ball] at H
    exact H.trans (measure_mono hpre)
  have H := ENNReal.toReal_mono (h.finite x hr hs) hbound
  unfold B at H
  rw [Measure.addHaar_ball_of_pos vol (φ x) (mul_pos hm hr), ENNReal.toReal_mul,
    ENNReal.coe_toReal, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    mul_pow, ← measureReal_def, ← measureReal_def] at H
  exact le_trans (le_of_eq (by ac_rfl)) H

theorem pos (x : Y) {r : ℝ} (hr : 0 < r) (hs : r ≤ 4 * ρ) :
    ν (ball x r) ≠ 0 := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  have he : 0 < vol.real (ball 0 1) :=
    ENNReal.toReal_pos_iff.mpr ⟨measure_ball_pos _ _ zero_lt_one, measure_ball_lt_top⟩
  have hm := h.coLip
  have ha := h.density
  have H : 0 < ν.real (ball x r) := lt_of_lt_of_le (by positivity) (h.lower x hr hs)
  exact (ENNReal.toReal_pos_iff.mp H).1.ne'

/-- The unit-ball factor cancels, so the doubling constant is independent
of the normalization of Haar measure. -/
theorem doubling (x : Y) {r : ℝ} (hr : 0 < r) (hs : r ≤ 2 * ρ) :
    ν.real (ball x (2 * r)) ≤
      ((b : ℝ) * (4 * (L : ℝ)) ^ Module.finrank ℝ E /
        ((a : ℝ) * (m : ℝ) ^ Module.finrank ℝ E)) * ν.real (ball x r) := by
  have hm := h.coLip
  have ha := h.density
  apply (h.upper x (show 0 < 2 * r by positivity) (by linarith)).trans
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (h.lower x hr (by linarith))
    (show 0 ≤ (b : ℝ) * (4 * (L : ℝ)) ^ Module.finrank ℝ E by positivity))
  rw [show (4 : ℝ) * (L : ℝ) = 2 * (2 * L) by ring, mul_pow 2 r, mul_pow 2 (2 * (L : ℝ))]
  exact le_of_eq (by ring)

theorem integrable [ProperSpace Y] {v : Y → ℝ} (hv : Continuous v) (x : Y)
    {r : ℝ} (hr : 0 < r) (hs : r ≤ 2 * ρ) : IntegrableOn v (ball x r) ν := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall x r).exists_bound_of_continuousOn hv.continuousOn
  apply IntegrableOn.of_bound (lt_top_iff_ne_top.mpr (h.finite x hr (by linarith)))
    hv.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
  exact hC _ (ball_subset_closedBall hy)

end LeafVolumeCharts

/-- Volume control and the mean estimate together give the local input
required by the critical energy argument. -/
theorem LocalPoincare.of_charts [ProperSpace Y] {v : Y → ℝ} {d : ℕ} {A Λ : ℝ}
    (h : LeafVolumeCharts ν vol ρ m L a b) (hd : Module.finrank ℝ E = d)
    (hv : Continuous v) (hr : 0 < ρ) (hs : ρ ≤ 1 / 16) (hA : 0 ≤ A) (hΛ : 1 ≤ Λ)
    (hp : ∀ x r, 0 < r → r ≤ 2 * ρ →
      (∫ z in ball x r, |v z - (⨍ w in ball x r, v w ∂ν)| ∂ν) ≤
        ν.real (ball x r) * (A * (μ.real (ball x (Λ * r)))^((d : ℝ)⁻¹))) :
    LocalPoincare v ν μ d A ((b : ℝ) * (4 * (L : ℝ)) ^ d / ((a : ℝ) * (m : ℝ) ^ d)) Λ ρ := by
  subst d
  exact ⟨hr, hs, hA, by positivity, hΛ, fun x _ => h.pos x, fun x _ => h.finite x,
    fun x _ => h.integrable hv x, fun x _ => h.doubling x, hp⟩

section Diameter

variable [ProperSpace Y] {v : Y → ℝ} {d : ℕ} {A B K H Λ : ℝ} {S T : Set Y}
  (hc : IsPreconnected S) (seg : HasSegments Y)
  (hk : 0 ≤ K) (hh : 1 ≤ H) (hr : 0 < ρ) (hs : ρ ≤ 1 / 16)
  (hd : Module.finrank ℝ E = d) (charts : LeafVolumeCharts ν vol ρ m L a b)
  (h₁ : ∀ x ∈ S, v x = 1) (h₀ : ∀ x ∉ T, v x = 0)
  (cut : CutoffTransport d B K H v ν μ) (hA : 0 ≤ A) (hΛ : 1 ≤ Λ)
  (hp : ∀ x r, 0 < r → r ≤ 2 * ρ →
    (∫ z in ball x r, |v z - (⨍ w in ball x r, v w ∂ν)| ∂ν) ≤
      ν.real (ball x r) * (A * (μ.real (ball x (Λ * r)))^((d : ℝ)⁻¹)))

/-- The diameter constant expressed using the density, metric, cutoff and
Poincaré constants. No volume of the entire leaf enters. -/
noncomputable def chartEnergyConstant (d : ℕ) (m L a b : ℝ≥0) (A B Λ ρ : ℝ) : ℝ :=
  let D := (b : ℝ) * (4 * (L : ℝ)) ^ d / ((a : ℝ) * (m : ℝ) ^ d)
  2 * ((1 + 2 * Λ) * ρ) * (12 * (D^2 * A))^d * B

include hc seg hk hh hr hs hd charts h₁ h₀ cut hA hΛ hp

/-- Continuity of the transported cutoff follows from the segment
estimate. The local charts provide the volume and integrability inputs. -/
theorem EnergyData.of_charts :
    EnergyData d (chartEnergyConstant d m L a b A B Λ ρ) K H ρ S T := by
  have he : mY = borel Y := BorelSpace.measurable_eq
  subst mY
  let := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  have hv : Continuous v := by
    have hspeed := cut.lip seg (zero_le_one.trans hh)
    have hlip : LipschitzWith ⟨4 * H, by linarith⟩ v := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [Real.dist_eq]
      exact abs_sub_le_iff.mpr ⟨hspeed x y, by rw [dist_comm]; exact hspeed y x⟩
    exact hlip.continuous
  exact ⟨hc,seg,hh,hk,v,ν,μ,A,B,_,Λ,le_rfl,h₁,h₀,cut,
    LocalPoincare.of_charts charts hd hv hr hs hA hΛ hp⟩

/-- The critical diameter bound, directly from chart bounds, the cutoff
transport and the weak mean inequality. -/
theorem EnergyData.dist_le_of_charts {x y : Y}
    (h : ∀ q : Y, ¬ ball q ρ ⊆ T) (hx : x ∈ S) (hy : y ∈ S) :
    dist x y ≤ chartEnergyConstant d m L a b A B Λ ρ * K^(d-1) * (1 + Real.log H)^d :=
  (EnergyData.of_charts hc seg hk hh hr hs hd charts h₁ h₀ cut hA hΛ hp).dist_le h hx hy

end Diameter

end OneSided
