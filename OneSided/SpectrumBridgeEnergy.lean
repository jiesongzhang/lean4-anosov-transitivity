module

public import OneSided.SpectrumBridgeLeaf
public import OneSided.FrameEstimates

/-!
# Critical energy and mean estimates of the inverse disks

Apply the disk analysis of §4 to the restrictions of F⁻ⁿ to a *fixed*
ball. The cutoff is exactly one fixed function composed with Fⁿ.
The same measure, scale, frame and Poincaré constants work for every
iterate, and the exponent on the exact-time distortion is d−1.
-/

@[expose] public section

open Metric Set Function MeasureTheory
open scoped NNReal ENNReal
namespace OneSided.SpectrumBridge.LiftedLeaf

variable {M E W : Type} [MetricSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [MetricSpace W] [MeasurableSpace W] [BorelSpace W] [ProperSpace W]
  {f : M → M} {C : Cocycle f E} (H : LiftedLeaf C W) (vol : Measure E) [vol.IsAddHaarMeasure]
  {d : ℕ} (frame : (Fin d → ℝ) ≃L[ℝ] E) (hd : Module.finrank ℝ E = d)

variable [Nontrivial E]

theorem volume_locally_finite : IsLocallyFiniteMeasure (H.frames.volume vol) := by
  have hv := (H.frames.normalized vol).volume_charts (d := Module.finrank ℝ E) rfl
  have hr := H.frames.radius
  exact ⟨fun x => ⟨ball x H.ρ, ball_mem_nhds x hr, (hv.finite x hr (by linarith)).lt_top⟩⟩

/-- Disk with the inverse iterate as its map. -/
noncomputable def disk (o : W) (n : ℕ) :
    SmoothDisk d E o H.ρ H.F.symm^[n] :=
  H.frames.disk H.frames vol frame H.frames.radius (by linarith [H.frames.radius]) hd
    (H.F.symm.continuous.iterate n).continuousOn (H.back n) (fun u _ => H.backward n u)

omit [Nontrivial E] [BorelSpace E] [FiniteDimensional ℝ E] [ProperSpace W] [BorelSpace W] in
/-- A single fixed cutoff on the original stable leaf. -/
noncomputable def phi (o x : W) := max 0 (RadialGeometry.cut o H.ρ H.c x)

omit [Nontrivial E] in
/-- There is only one preimage. Thus the fiberwise maximum in the
general disk theorem is the usual pullback by the forward iterate. -/
theorem disk_cutoff (o : W) (n : ℕ) (x : W) :
    (H.disk vol frame hd o n).cutoff x = H.phi o (H.F^[n] x) := by
  let Q := H.disk vol frame hd o n
  have hχ (u : W) : H.phi o u = max 0 (Q.χ u) := rfl
  rw [hχ]
  apply le_antisymm
  · apply csSup_le (insert_nonempty _ _)
    rintro _ (rfl | ⟨u,⟨_,hu⟩,rfl⟩)
    · exact le_max_left _ _
    · change H.F.symm^[n] u = x at hu
      rw [← hu,H.undo]
      exact le_max_right _ _
  · refine max_le (Q.nonneg x) ?_
    by_cases h : H.F^[n] x ∈ closedBall o H.ρ
    · have hi := Q.le_cutoff h
      rwa [H.reverse] at hi
    · exact (le_of_not_gt fun hp => h (ball_subset_closedBall
        (Q.support (subset_closure hp)))).trans (Q.nonneg x)

noncomputable def budget (vol : Measure E) (frame : (Fin d → ℝ) ≃L[ℝ] E) : ℝ :=
  (3 * ‖frame.toContinuousLinearMap‖)^d *
    SmoothDisk.volumeCost vol ((9/8)^d) (33/32) d

noncomputable def factor (d : ℕ) : ℝ :=
  ((((9/8 : ℝ≥0)^d) : ℝ) * (4 * ((33/32 : ℝ≥0) : ℝ)) ^ d /
   ((((8/9 : ℝ≥0)^d) : ℝ) * ((31/32 : ℝ≥0) : ℝ) ^ d))

noncomputable def lipBound : ℝ := 2 + (33/32) * (H.B * (33/32)) / H.ρ

variable [CompactSpace M]

theorem transport (o : W) (n : ℕ) :
    let Q := H.disk vol frame hd o n
    let ν := H.frames.volume vol
    CutoffTransport d (budget vol frame) (C.Ks n) H.lipBound Q.cutoff ν (Q.energy ν) := by
  let Q := H.disk vol frame hd o n
  let J := H.frames.normalized vol
  have hs : H.ρ ≤ 2 * H.ρ := by linarith [H.frames.radius]
  have hm : Measurable fun u : closedBall o H.ρ => Q.branchNorm u.val :=
    J.disk_measurable J H.frames.radius hs hd frame
      (H.F.symm.continuous.iterate n).continuousOn (H.back n) (fun u _ => H.backward n u)
      (H.F.symm.continuous.iterate n).measurable
      (fun _ => H.frames.param_borel.comp (measurable_subtype_coe.prodMk measurable_const))
      H.frames.coord_borel
  have hw : 0 ≤ SmoothDisk.volumeCost vol ((9/8)^d) (33/32) d := by
    unfold SmoothDisk.volumeCost
    positivity
  apply Q.transport hm (Q.normalized_area J J) hw (Q.disk_volume (J.volume_charts hd) hs)
    (fun u _ => H.distortion_back n u)
  intro u _
  apply add_le_add le_rfl
  exact div_le_div_of_nonneg_right (H.forward_norm n (H.F.symm^[n] u)) H.frames.radius.le

/-- The critical energy is constructed from the derivatives of the
actual cutoff. Its total mass and weak Poincaré inequality follow from
the same chart data. -/
theorem estimate (o : W) (n : ℕ) :
    let Q := H.disk vol frame hd o n
    let ν := H.frames.volume vol
    let m := Q.energy ν
    IsFiniteMeasure m ∧ m.real univ ≤ C.Ks n ^ (d-1) * budget vol frame ∧
    Measurable Q.cutoff ∧
    LocalPoincare Q.cutoff ν m d (SmoothDisk.meanCost vol frame) (factor d) (9/8) H.ρ := by
  let Q := H.disk vol frame hd o n
  let ν := H.frames.volume vol
  let J := H.frames.normalized vol
  have h := H.transport vol frame hd o n
  have hk : 0 ≤ C.Ks n := zero_le_one.trans ((distortion_ge_one _).trans (C.le_Ks n (H.p o)))
  obtain ⟨hm,hb⟩ := h.total hk
  have hl : 0 ≤ H.lipBound := by
    unfold lipBound
    have := H.bound
    have := H.frames.radius
    positivity
  have hL : LipschitzWith ⟨4 * H.lipBound,by positivity⟩ Q.cutoff := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    have ht := h.lip H.seg hl
    rw [Real.dist_eq]
    exact abs_sub_le_iff.mpr ⟨ht u v,by rw [dist_comm]; exact ht v u⟩
  exact ⟨hm,hb.trans_eq (mul_comm _ _),hL.continuous.measurable,
    LocalPoincare.of_charts (J.volume_charts hd) hd hL.continuous H.frames.radius H.small
      (SmoothDisk.meanCost_nonneg vol frame) (by norm_num : (1:ℝ) ≤ 9/8)
      (Q.intrinsic_mean J hm ⟨_,hL⟩)⟩

end OneSided.SpectrumBridge.LiftedLeaf
