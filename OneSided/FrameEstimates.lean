module

public import OneSided.ChartVolume
public import OneSided.IntrinsicMean

/-!
# One cost for all disks in a family of leaf frames

Only the reference Haar measure, the vector-space basis and the scale
occur in the constant. All three can be fixed before selecting the disk.
-/

@[expose] public section

open Metric Set MeasureTheory Module
open scoped NNReal ENNReal

namespace OneSided.LeafFrames

variable {S Y E : Type} [MetricSpace S] [MetricSpace Y] [MeasurableSpace S] [MeasurableSpace Y]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    {d : ℕ} {ρ r : ℝ} {x : S} {g : S → Y}
    {c : S → OpenPartialHomeomorph E S} {b : Y → OpenPartialHomeomorph E Y}
    (H : LeafFrames c ρ) (J : LeafFrames b ρ)

noncomputable def cost (vol : Measure E) (frame : (Fin d → ℝ) ≃L[ℝ] E) (ρ : ℝ) :=
  max 2 (chartEnergyConstant d (31/32) (33/32) ((8/9)^d) ((9/8)^d)
    (SmoothDisk.meanCost vol frame)
    ((3 * ‖frame.toContinuousLinearMap‖)^d *
      SmoothDisk.volumeCost vol ((9/8)^d) (33/32) d) (9/8) ρ)

variable [Nontrivial E]

include H in
theorem subdisk_radius {o : S} {R : ℝ} (hx : x ∈ closedBall o R)
    (hr : R < ρ/2) (hs : closedBall x r ⊆ closedBall o R) : r ≤ 2 * ρ := by
  by_contra! h
  obtain ⟨w,hw⟩ := exists_ne (0 : E)
  have hw' := norm_pos_iff.mpr hw
  let z := (3*ρ/2/‖w‖) • w
  have hρ := H.radius
  have hn : ‖z‖ = 3*ρ/2 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ hw'.ne']
  have hz := H.source x (show z ∈ ball 0 (4*ρ) by rw [mem_ball,dist_zero_right,hn]; linarith)
  have h₁ := (H.param x).dist_le_mul z hz 0 (H.source x (mem_ball_self (by linarith)))
  rw [H.center,dist_zero_right,hn] at h₁
  norm_num at h₁
  have h₂ : c x z ∈ closedBall o R := hs (mem_closedBall.mpr (by linarith))
  have h₃ := (H.coord x).dist_le_mul _ ((c x).map_source hz) _
    (H.center_target x)
  have he : (c x).symm x = 0 := by
    have hi := (c x).left_inv (H.source x (mem_ball_self (by linarith)))
    rwa [H.center] at hi
  rw [(c x).left_inv hz,he,dist_zero_right,hn] at h₃
  norm_num at h₃
  linarith [dist_triangle_right (c x z) x o,mem_closedBall.mp h₂,mem_closedBall.mp hx]

variable [BorelSpace S] [BorelSpace Y] [BorelSpace E] [FiniteDimensional ℝ E]
    [ProperSpace S] [ProperSpace Y] (vol : Measure E) [vol.IsAddHaarMeasure]
    (frame : (Fin d → ℝ) ≃L[ℝ] E) (hr : 0 < r) (hs : r ≤ 2 * ρ)
    (hd : finrank ℝ E = d) (hc : ContinuousOn g (closedBall x r))
    (T : S → E ≃L[ℝ] E)
    (hT : ∀ u ∈ closedBall x r, HasStrictFDerivAt ((b (g u)).symm ∘ g ∘ c u)
      (T u).toContinuousLinearMap 0)

noncomputable def disk : SmoothDisk d E x r g :=
  (H.normalized vol).disk (J.normalized vol) hr hs hd frame hc T hT

noncomputable def estimates (hρ : ρ ≤ 1/16) (hS : HasSegments S) (hY : HasSegments Y)
    (hg : Measurable g) :
    (H.disk J vol frame hr hs hd hc T hT).Estimates ρ (cost vol frame ρ) := by
  let P := H.disk J vol frame hr hs hd hc T hT
  let H' := H.normalized vol
  let J' := J.normalized vol
  have hm : Measurable fun u : closedBall x r => P.branchNorm u.val :=
    H'.disk_measurable J' hr hs hd frame hc T hT hg
      (fun _ => H.param_borel.comp (measurable_subtype_coe.prodMk measurable_const)) J.coord_borel
  exact P.estimates H' J' hS hY hs hρ hm (SmoothDisk.meanCost_nonneg vol P.frame)
    (by norm_num : (1:ℝ) ≤ 9/8) (P.intrinsic_mean J') (le_max_right _ _)

end OneSided.LeafFrames
