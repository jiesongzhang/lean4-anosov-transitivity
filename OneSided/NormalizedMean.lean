module

public import OneSided.NormalizedCharts

/-!
# Coordinate data for the intrinsic mean inequality

An intrinsic ball of radius t lies inside a coordinate ball of radius
33t/32. The latter parametrizes a region in the intrinsic ball of
radius 9t/8. The same charts control both the change of measure and the
change of derivative.
-/

@[expose] public section

open Metric Set Topology MeasureTheory Function Filter
open scoped NNReal ENNReal

namespace OneSided

variable {S Y : Type} [MetricSpace S] [MetricSpace Y] [MeasurableSpace Y]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  {vol : Measure E} {ν : Measure Y} {ρ t : ℝ} {d : ℕ}

namespace NormalizedCharts

variable {c : Y → OpenPartialHomeomorph E Y} (H : NormalizedCharts c vol ν ρ)

include H

theorem source_small (y : Y) (hs : t ≤ 2 * ρ) : ball 0 (33/32 * t) ⊆ (c y).source :=
  (ball_subset_ball (by linarith [H.radius])).trans (H.source y)

theorem target_small (y : Y) (hs : t ≤ 2 * ρ) : ball y t ⊆ (c y).target :=
  (ball_subset_ball (by linarith [H.radius])).trans (H.target y)

theorem to_coords (y : Y) (hs : t ≤ 2 * ρ) :
    MapsTo (c y).symm (ball y t) (ball 0 (33/32 * t)) := by
  intro u hu
  rw [mem_ball,dist_zero_right]
  exact (H.fit y (H.target_small y hs hu)).2.trans_lt
    (mul_lt_mul_of_pos_left (mem_ball.mp hu) (by norm_num))

theorem from_coords (y : Y) (hs : t ≤ 2 * ρ) :
    MapsTo (c y) (ball 0 (33/32 * t)) (ball y (9/8 * t)) := by
  intro z hz
  have h := (H.param y).dist_le_mul _ (H.source_small y hs hz) _ (H.origin y)
  rw [H.center y,dist_zero_right] at h
  norm_num at h
  rw [mem_ball,dist_zero_right] at hz
  exact mem_ball.mpr (by linarith [norm_nonneg z])

variable [BorelSpace Y] [ProperSpace Y] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

/-- Upper density comparison for the coordinate oscillation integral. -/
theorem upper_map (hd : Module.finrank ℝ E = d) (y : Y) (hs : t ≤ 2 * ρ) :
    (ν.restrict (ball y t)).map (c y).symm ≤
      ENNReal.ofReal ((9/8)^d) • vol.restrict (ball 0 (33/32 * t)) := by
  let U := (c y).symm '' ball y t
  have hb := H.target_small y hs
  have hm : MeasurableSet U := measurableSet_ball.image_of_continuousOn_injOn
    ((c y).symm.continuousOn.mono hb) ((c y).symm.injOn.mono hb)
  rw [H.map_volume y hb measurableSet_ball]
  apply le_trans (b := ENNReal.ofReal ((9/8)^d) • vol.restrict U)
  · rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [ae_restrict_mem hm] with z hz
    obtain ⟨u,hu,rfl⟩ := hz
    exact (H.density_bounds hd y ((c y).map_target (hb hu))).2
  · intro s
    exact mul_le_mul_right (Measure.restrict_mono (H.to_coords y hs).image_subset le_rfl s) _

end NormalizedCharts

namespace SmoothDisk

variable {x : S} {r : ℝ} {g : S → Y} (P : SmoothDisk d E x r g)
  (H : NormalizedCharts (fun y => (P.dst y).symm) vol ν ρ)

include H

/-- The transition starts in the centered frame and ends in the fixed
coordinate chart. Its inverse is the given transition followed by the
inverse of the frame. -/
theorem mean_transition (y : Y) (z : E) (hz : z ∈ (P.dst y).target) :
    ∃ (u : (Fin d → ℝ) → E) (T : (Fin d → ℝ) ≃L[ℝ] E),
      u 0 = z ∧ HasFDerivAt u T.toContinuousLinearMap 0 ∧
      ‖T.symm.toContinuousLinearMap‖ ≤ ‖P.frame.symm.toContinuousLinearMap‖ * (9/8) ∧
      ((P.dst y).symm ∘ u) =ᶠ[𝓝 0] P.chart ((P.dst y).symm z) := by
  let v := (P.dst y).symm z
  let u := P.dst y ∘ P.chart v
  have h₀ : u 0 = z := by unfold u; rw [comp_apply,P.chart_zero]; exact (P.dst y).right_inv hz
  have hd : HasFDerivAt (P.dst y ∘ (P.dst v).symm)
      (H.A y z).symm.toContinuousLinearMap (P.frame 0) := by
    rw [map_zero]
    exact (H.inverse_transition y hz).hasFDerivAt
  refine ⟨u,P.frame.trans (H.A y z).symm,h₀,
    hd.comp 0 P.frame.toContinuousLinearMap.hasFDerivAt,?_,?_⟩
  · exact (P.frame.symm.toContinuousLinearMap.opNorm_comp_le
      (H.A y z).toContinuousLinearMap).trans
      (mul_le_mul_of_nonneg_left (H.bounds y hz).1 (norm_nonneg _))
  · have hc : ContinuousAt (P.chart v) 0 := by
      apply ContinuousAt.comp _ P.frame.continuous.continuousAt
      rw [map_zero]
      exact (P.dst v).symm.continuousAt (H.origin v)
    have ht := hc.tendsto
    rw [P.chart_zero] at ht
    exact ht.eventually ((P.dst y).eventually_left_inverse ((P.dst y).map_target hz))

variable [BorelSpace Y] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

/-- The energy estimate used for a Lipschitz extension from the coordinate
ball. Its values farther out play no role. -/
theorem coordinate_energy (y : Y) (hs : t ≤ 2 * ρ) {f : E → ℝ}
    (hf : EqOn f (P.cutoff ∘ (P.dst y).symm) (ball 0 (33/32*t))) :
    (∫⁻ z in ball 0 (33/32*t), ENNReal.ofReal (‖fderiv ℝ f z‖ ^ d) ∂vol) ≤
      ENNReal.ofReal ((‖P.frame.symm.toContinuousLinearMap‖ * (9/8)) ^ d / (8/9)^d) *
        P.energy ν (ball y (9/8*t)) := by
  have h := H.source_small y hs
  exact P.mean_energy isOpen_ball measurableSet_ball
    ((P.dst y).symm.continuousOn.mono h) ((P.dst y).symm.injOn.mono h)
    (H.from_coords y hs) (by positivity)
    (fun s hs => H.volume_lower P.dim y s (hs.trans h)) hf
    (fun z hz => P.mean_transition H y z (h hz))

end SmoothDisk
end OneSided
