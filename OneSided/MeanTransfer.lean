module

public import OneSided.CriticalMean
public import OneSided.NormalizedMean

/-!
# Transport of mean oscillation to intrinsic balls

The center used in the Euclidean Poincaré estimate can differ from the
intrinsic mean. Comparing with an arbitrary constant costs a factor two.
-/

@[expose] public section

open Set Metric MeasureTheory Module Filter
open scoped NNReal ENNReal

namespace OneSided

namespace BallPoincare

theorem recenter {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {f : X → ℝ} (hf : Integrable f μ) (c : ℝ) :
    (∫ u, |f u - (⨍ v, f v ∂μ)| ∂μ) ≤ 2 * ∫ u, |f u - c| ∂μ := by
  let m := ⨍ v, f v ∂μ
  have hc : Integrable (fun u => |f u - c|) μ := (hf.sub (integrable_const c)).abs
  have hn := norm_integral_le_integral_norm (μ := μ) (fun u => f u - c)
  rw [integral_sub hf (integrable_const _),integral_const,← measure_smul_average μ f,
    ← smul_sub,norm_smul,Real.norm_of_nonneg measureReal_nonneg] at hn
  have h : (∫ _ : X, |m - c| ∂μ) ≤ ∫ u, |f u - c| ∂μ := by
    simpa only [integral_const,smul_eq_mul,Real.norm_eq_abs,m] using hn
  rw [two_mul]
  apply le_trans _ (add_le_add le_rfl h)
  rw [← integral_add hc (integrable_const _)]
  apply integral_mono (hf.sub (integrable_const m) |>.abs) (hc.add (integrable_const _))
  intro u
  change |f u - m| ≤ |f u - c| + |m - c|
  simpa only [Real.dist_eq] using dist_triangle_right (f u) m c

end BallPoincare

namespace NormalizedCharts

variable {Y E : Type} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] [ProperSpace Y]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] [Nontrivial E] {ν : Measure Y} {vol : Measure E}
  [vol.IsAddHaarMeasure] {c : Y → OpenPartialHomeomorph E Y} {ρ t : ℝ} {d : ℕ}
  (H : NormalizedCharts c vol ν ρ) (hd : finrank ℝ E = d)

noncomputable def ratio (d : ℕ) : ℝ :=
  (33/32)^d / ((8/9)^d * (31/32)^d)

theorem ratio_pos (d : ℕ) : 0 < ratio d := by unfold ratio; positivity

include H hd

theorem mass_ratio (y : Y) (ht : 0 < t) (hs : t ≤ 2 * ρ) :
    vol.real (ball (0 : E) (33/32 * t)) ≤ ratio d * ν.real (ball y t) := by
  have hv := (H.volume_charts hd).lower y ht (by linarith [H.radius])
  rw [BallPoincare.mass_eq vol _ (by positivity),hd,mul_pow]
  rw [hd] at hv
  norm_num only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat] at hv
  apply le_trans _ (mul_le_mul_of_nonneg_left hv (ratio_pos d).le)
  unfold ratio
  exact le_of_eq (by field_simp)

theorem oscillation (y : Y) (ht : 0 < t) (hs : t ≤ 2 * ρ)
    {u : Y → ℝ} (hu : Continuous u) {f : E → ℝ} (hf : Continuous f)
    (he : EqOn f (u ∘ c y) (ball 0 (33/32*t))) (a : ℝ) :
    (∫ z in ball y t, |u z - (⨍ w in ball y t, u w ∂ν)| ∂ν) ≤
      2 * ((9/8)^d * ∫ z in ball 0 (33/32*t), |f z - a| ∂vol) := by
  let D := ball y t
  have hm := (H.volume_charts hd).finite y ht (by linarith [H.radius])
  have hm' : IsFiniteMeasure (ν.restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hm.lt_top⟩
  have hh₀ : IntegrableOn u D (ν.restrict D) :=
    hu.continuousOn.integrableOn_compact (isCompact_closedBall y t) |>.mono_set
      ball_subset_closedBall
  have hi : Integrable u (ν.restrict D) := by
    rwa [IntegrableOn, Measure.restrict_restrict measurableSet_ball, inter_self] at hh₀
  apply (BallPoincare.recenter hi a).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have hh : Continuous (fun z => |f z - a|) := (hf.sub continuous_const).abs
  have he' : EqOn (fun z => |u z - a|) (fun z => |f ((c y).symm z) - a|) D := by
    intro z hz
    change |u z - a| = |f ((c y).symm z) - a|
    rw [he (H.to_coords y hs hz),Function.comp_apply,(c y).right_inv (H.target_small y hs hz)]
  rw [setIntegral_congr_fun measurableSet_ball he',
    ← integral_map (((c y).symm.continuousOn.mono (H.target_small y hs)).aemeasurable
      measurableSet_ball) hh.aestronglyMeasurable]
  apply (integral_mono_measure (H.upper_map hd y hs) (Eventually.of_forall fun _ => abs_nonneg _)
    ((BallPoincare.integrable_ball vol hh).smul_measure ENNReal.ofReal_ne_top)).trans
  rw [integral_smul_measure,smul_eq_mul,ENNReal.toReal_ofReal (by positivity)]

end NormalizedCharts
end OneSided
