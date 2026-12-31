module

public import OneSided.MeanTransfer
public import OneSided.NormalizedDisk

/-!
# The intrinsic weak mean bound from normalized charts

The dilation and the cost are uniform in the transported disk.
The Lipschitz constant of the cutoff can depend on the disk and
disappears from the resulting inequality.
-/

@[expose] public section
open Set Metric MeasureTheory Module Filter
open scoped NNReal ENNReal

namespace OneSided.SmoothDisk

variable {S Y E : Type} [MetricSpace S] [MetricSpace Y] [MeasurableSpace Y]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] {d : ℕ}
  {ν : Measure Y} {vol : Measure E} {ρ t r : ℝ} {x : S} {g : S → Y}

noncomputable def innerCost (frame : (Fin d → ℝ) ≃L[ℝ] E) :=
  (‖frame.symm.toContinuousLinearMap‖ * (9/8)) ^ d / (8/9)^d

noncomputable def meanCost (vol : Measure E) (frame : (Fin d → ℝ) ≃L[ℝ] E) :=
  2 * ((9/8)^d * (NormalizedCharts.ratio d * BallPoincare.criticalConstant vol d
    (innerCost frame)))

theorem meanCost_nonneg (vol : Measure E) (frame : (Fin d → ℝ) ≃L[ℝ] E) :
    0 ≤ meanCost vol frame := by
  unfold meanCost innerCost BallPoincare.criticalConstant
  have := NormalizedCharts.ratio_pos d
  have : 0 ≤ vol.real (ball 0 1) := measureReal_nonneg
  positivity

variable [BorelSpace Y] [ProperSpace Y] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  [vol.IsAddHaarMeasure] (P : SmoothDisk d E x r g)
  (H : NormalizedCharts (fun y => (P.dst y).symm) vol ν ρ)

include H in
theorem intrinsic_mean (hm : IsFiniteMeasure (P.energy ν))
    (hl : ∃ c : ℝ≥0, LipschitzWith c P.cutoff) (y : Y) (t : ℝ)
    (ht : 0 < t) (hs : t ≤ 2 * ρ) :
    (∫ z in ball y t, |P.cutoff z - (⨍ w in ball y t, P.cutoff w ∂ν)| ∂ν) ≤
      ν.real (ball y t) * (meanCost vol P.frame *
        ((P.energy ν).real (ball y (9/8 * t)))^((d : ℝ)⁻¹)) := by
  obtain ⟨K,hK⟩ := hl
  obtain ⟨f,hf,he⟩ :=
    (hK.comp_lipschitzOnWith ((H.param y).mono (H.source_small y hs))).extend_real
  have hu := P.coordinate_energy H y hs he.symm
  have hC : 0 ≤ innerCost P.frame := by unfold innerCost; positivity
  have hv : 0 ≤ BallPoincare.criticalConstant vol d (innerCost P.frame) := by
    have : 0 ≤ vol.real (ball 0 1) := measureReal_nonneg
    unfold BallPoincare.criticalConstant
    positivity
  have hw := BallPoincare.critical vol hf 0 (by positivity : 0 < 33/32*t)
    P.dim hC (measure_ne_top (P.energy ν) (ball y (9/8 * t))) hu
  apply (H.oscillation P.dim y ht hs hK.continuous hf.continuous he.symm
    (⨍ z in ball 0 (33/32*t), f z ∂vol)).trans
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hw.trans (mul_le_mul_of_nonneg_right (H.mass_ratio P.dim y ht hs) (by positivity)))
    (by positivity)) (by norm_num)) ?_
  unfold meanCost
  rw [measureReal_def (μ := P.energy ν)]
  exact le_of_eq (by ring)

end OneSided.SmoothDisk
