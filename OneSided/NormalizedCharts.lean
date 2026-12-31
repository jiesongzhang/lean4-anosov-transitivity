module

public import OneSided.RadialDisk
public import OneSided.MeanCharts
public import OneSided.IntrinsicPatch
public import OneSided.DiskMeasurable

/-!
# A common system of leaf charts for volume and energy

Use centered charts on a fixed scale and normalize the volume in each
parametrization by the determinant of its transition to the chart at
the point of evaluation. Bounds on transition derivatives, their
inverses, and volume densities follow from the two Lipschitz estimates.
-/

@[expose] public section

open Metric Set Topology MeasureTheory Function Filter
open scoped NNReal ENNReal

namespace OneSided

variable {S : Type} [MetricSpace S] [MeasurableSpace S]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- The only measure assumption concerns the leaf volume in a single
chart at a time. The two Lipschitz bounds apply on the chart domains. -/
structure NormalizedCharts (c : S → OpenPartialHomeomorph E S)
    (vol : Measure E) (μ : Measure S) (ρ : ℝ) where
  radius : 0 < ρ
  center : ∀ x, c x 0 = x
  source : ∀ x, ball 0 (4 * ρ) ⊆ (c x).source
  target : ∀ x, ball x (4 * ρ) ⊆ (c x).target
  param : ∀ x, LipschitzOnWith (33/32) (c x) (c x).source
  coord : ∀ x, LipschitzOnWith (33/32) (c x).symm (c x).target
  A : S → E → E ≃L[ℝ] E
  transition : ∀ x z, z ∈ (c x).source →
    HasStrictFDerivAt ((c (c x z)).symm ∘ c x) (A x z).toContinuousLinearMap z
  w : S → E → ℝ≥0∞
  measurable : ∀ x, Measurable (w x)
  density : ∀ x z, z ∈ (c x).source → w x z = ENNReal.ofReal |(A x z).toContinuousLinearMap.det|
  volume : ∀ x t, t ⊆ (c x).source → MeasurableSet t →
    μ (c x '' t) = ∫⁻ z in t, w x z ∂vol

namespace NormalizedCharts

variable {c : S → OpenPartialHomeomorph E S} {vol : Measure E}
  {μ : Measure S} {ρ : ℝ} (H : NormalizedCharts c vol μ ρ)

include H

theorem origin (x : S) : 0 ∈ (c x).source :=
  H.source x (mem_ball_self (by linarith [H.radius]))

theorem base (x : S) : x ∈ (c x).target :=
  H.target x (mem_ball_self (by linarith [H.radius]))

theorem centered (x : S) : (c x).symm x = 0 := by
  have h := (c x).left_inv (H.origin x)
  rwa [H.center x] at h

theorem local_coord (x : S) : ∃ U ∈ 𝓝 x, LipschitzOnWith (9/8) (c x).symm U :=
  ⟨_,(c x).open_target.mem_nhds (H.base x), (H.coord x).weaken (by rw [← NNReal.coe_le_coe]; norm_num)⟩

/-- The distance bounds required by the radial cutoff. -/
theorem fit (x : S) {y : S} (hy : y ∈ (c x).target) :
    31/32 * dist y x ≤ ‖(c x).symm y‖ ∧ ‖(c x).symm y‖ ≤ 33/32 * dist y x := by
  have h₁ := (H.param x).dist_le_mul _ ((c x).map_target hy) _ (H.origin x)
  have h₂ := (H.coord x).dist_le_mul _ hy _ (H.base x)
  rw [(c x).right_inv hy, H.center x, dist_zero_right] at h₁
  rw [H.centered x, dist_zero_right] at h₂
  norm_num at h₁ h₂
  exact ⟨by linarith [dist_nonneg (x := y) (y := x)], h₂⟩

theorem transition_norm (x y : S) {z : E} (hz : z ∈ (c x).source)
    (hy : c x z ∈ (c y).target) {A : E →L[ℝ] E}
    (hd : HasFDerivAt ((c y).symm ∘ c x) A z) : ‖A‖ ≤ 9/8 := by
  let U := (c x).source ∩ c x ⁻¹' (c y).target
  have hU : U ∈ 𝓝 z := inter_mem ((c x).open_source.mem_nhds hz)
    (((c x).continuousAt hz).preimage_mem_nhds ((c y).open_target.mem_nhds hy))
  have hl := (H.coord y).comp ((H.param x).mono (show U ⊆ _ from inter_subset_left))
    (fun _ h => h.2)
  exact (hd.le_of_lipschitzOn hU hl).trans (by norm_num)

/-- The reverse transition at the center of the second chart. -/
theorem inverse_transition (x : S) {z : E} (hz : z ∈ (c x).source) :
    HasStrictFDerivAt ((c x).symm ∘ c (c x z)) (H.A x z).symm.toContinuousLinearMap 0 := by
  let y := c x z
  have hy : y ∈ (c x).target := (c x).map_source hz
  have he : ((c x).symm ∘ c y) 0 = z := by
    rw [comp_apply, H.center y]
    exact (c x).left_inv hz
  have hc : ContinuousAt ((c x).symm ∘ c y) 0 := by
    apply ContinuousAt.comp _ ((c y).continuousAt (H.origin y))
    exact (c x).symm.continuousAt (by rw [H.center y]; exact hy)
  have hd : HasStrictFDerivAt ((c y).symm ∘ c x) (H.A x z).toContinuousLinearMap
      (((c x).symm ∘ c y) 0) := by rw [he]; exact (H.transition x z hz)
  apply HasStrictFDerivAt.of_local_left_inverse hc hd
  have ht := ((c y).continuousAt (H.origin y)).tendsto
  rw [H.center y] at ht
  filter_upwards [ht.eventually ((c x).eventually_right_inverse hy),
    (c y).eventually_left_inverse (H.origin y)] with v hv hw
  simp only [comp_apply,hv,hw]

theorem bounds (x : S) {z : E} (hz : z ∈ (c x).source) :
    ‖(H.A x z).toContinuousLinearMap‖ ≤ 9/8 ∧
    ‖(H.A x z).symm.toContinuousLinearMap‖ ≤ 9/8 :=
  ⟨H.transition_norm x _ hz (H.base _) (H.transition x z hz).hasFDerivAt,
   H.transition_norm _ x (H.origin _) (by rw [H.center]; exact (c x).map_source hz)
    (H.inverse_transition x hz).hasFDerivAt⟩

/-- The same maps give the radial cutoff on every sufficiently small disk. -/
theorem radial (x : S) {r : ℝ} (hr : 0 < r) (hs : r ≤ 2 * ρ) : RadialGeometry x r c := by
  have hsub := (closedBall_subset_ball (x := x) (show r < 4 * ρ by linarith)).trans (H.target x)
  refine ⟨hr, fun u _ => ⟨H.origin u, H.center u⟩, fun _ hu => H.fit _ (hsub hu), ?_⟩
  intro u hu
  have hz := (c x).map_target (hsub hu)
  have h := H.inverse_transition x hz
  rw [(c x).right_inv (hsub hu)] at h
  exact ⟨_,h,(H.bounds x hz).2⟩

/-- Use the chart at x on any subset D of the leaf. -/
noncomputable def chart (x : S) (D : Set S) : DensityChart c D vol μ where
  param := c x
  A := H.A x
  ρ := H.w x
  measurable := H.measurable x
  transition := fun z hz _ => (H.transition x z hz).hasFDerivAt
  density := fun z hz _ => H.density x z hz
  volume := fun t ht _ hm => H.volume x t ht hm

variable [FiniteDimensional ℝ E] [Nontrivial E] {d : ℕ}

omit H [MeasurableSpace E] in
private theorem det_bound (T : E ≃L[ℝ] E) (hd : Module.finrank ℝ E = d)
    (ht : ‖T.toContinuousLinearMap‖ ≤ 9/8) : |T.toContinuousLinearMap.det| ≤ (9/8)^d := by
  obtain ⟨s,hs,hu,_,he⟩ := singular_witness T hd
  rw [← he]
  apply le_trans (b := ∏ _i : Fin d, (9/8 : ℝ))
  · exact Finset.prod_le_prod₀ (fun i _ => hs i) (fun i _ => (hu i).trans ht)
  · simp [div_pow]

omit H [MeasurableSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
private theorem det_one (T : E ≃L[ℝ] E) :
    |T.toContinuousLinearMap.det| * |T.symm.toContinuousLinearMap.det| = 1 := by
  have he : T.toContinuousLinearMap.toLinearMap.comp T.symm.toContinuousLinearMap.toLinearMap =
      LinearMap.id := by ext v; exact T.apply_symm_apply v
  rw [← abs_mul, ← LinearMap.det_comp, he, LinearMap.det_id, abs_one]

/-- Both density constants depend only on the dimension. -/
theorem density_bounds (hd : Module.finrank ℝ E = d)
    (x : S) {z : E} (hz : z ∈ (c x).source) :
    ENNReal.ofReal ((8/9)^d) ≤ H.w x z ∧ H.w x z ≤ ENNReal.ofReal ((9/8)^d) := by
  rw [H.density x z hz]
  obtain ⟨h₁,h₂⟩ := H.bounds x hz
  refine ⟨ENNReal.ofReal_le_ofReal ?_, ENNReal.ofReal_le_ofReal (det_bound _ hd h₁)⟩
  have hi := det_bound (H.A x z).symm hd h₂
  apply le_of_mul_le_mul_right _ (show 0 < (9/8 : ℝ)^d by positivity)
  rw [← mul_pow, show (8/9:ℝ) * (9/8) = 1 by norm_num, one_pow]
  exact (det_one (H.A x z)).symm.trans_le (mul_le_mul_of_nonneg_left hi (abs_nonneg _))

theorem volume_lower (hd : Module.finrank ℝ E = d) (x : S)
    (t : Set E) (ht : t ⊆ (c x).source) (hm : MeasurableSet t) :
    ENNReal.ofReal ((8/9)^d) * vol t ≤ μ (c x '' t) := by
  rw [H.volume x t ht hm, ← setLIntegral_const]
  exact setLIntegral_mono' hm (fun _ hz => (H.density_bounds hd x (ht hz)).1)

theorem volume_upper (hd : Module.finrank ℝ E = d) (x : S)
    (t : Set E) (ht : t ⊆ (c x).source) (hm : MeasurableSet t) :
    μ (c x '' t) ≤ ENNReal.ofReal ((9/8)^d) * vol t := by
  rw [H.volume x t ht hm, ← setLIntegral_const]
  exact setLIntegral_mono' hm (fun _ hz => (H.density_bounds hd x (ht hz)).2)

variable [BorelSpace S] [BorelSpace E] [ProperSpace S]

omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem map_volume (x : S) {U : Set S} (hu : U ⊆ (c x).target) (hm : MeasurableSet U) :
    (μ.restrict U).map (c x).symm = (vol.restrict ((c x).symm '' U)).withDensity (H.w x) := by
  have hi := (c x).symm.injOn.mono hu
  have hc := (c x).symm.continuousOn.mono hu
  have ht := hm.image_of_continuousOn_injOn hc hi
  ext s hs
  have hsub : s ∩ ((c x).symm '' U) ⊆ (c x).source := by
    rintro _ ⟨_,y,hy,rfl⟩
    exact (c x).map_target (hu hy)
  have he : (c x).symm ⁻¹' s ∩ U = c x '' (s ∩ ((c x).symm '' U)) := by
    ext y
    constructor
    · rintro ⟨h,hy⟩
      exact ⟨(c x).symm y, ⟨h,mem_image_of_mem _ hy⟩, (c x).right_inv (hu hy)⟩
    · rintro ⟨_,⟨h,z,hz,rfl⟩,rfl⟩
      rw [(c x).right_inv (hu hz)]
      exact ⟨h,hz⟩
  rw [Measure.map_apply_of_aemeasurable (hc.aemeasurable hm) hs, Measure.restrict_apply' hm,
    he, H.volume _ _ hsub (hs.inter ht), withDensity_apply _ hs, Measure.restrict_restrict hs]

/-- Uniform metric and volume charts for the doubling argument. -/
theorem volume_charts (hd : Module.finrank ℝ E = d) :
    LeafVolumeCharts μ vol ρ (31/32) (33/32) ((8/9)^d) ((9/8)^d) := by
  apply LeafVolumeCharts.of_density (by norm_num) (by positivity)
  intro x
  let U := ball x (4 * ρ)
  have ht : MeasurableSet ((c x).symm '' U) := measurableSet_ball.image_of_continuousOn_injOn
    ((c x).symm.continuousOn.mono (H.target x)) ((c x).symm.injOn.mono (H.target x))
  refine ⟨(c x).symm, (c x).symm '' U, H.w x, (H.coord x).mono (H.target x), ?_, ?_,
    H.map_volume x (H.target x) measurableSet_ball, ?_, ?_⟩
  · intro y hy
    rw [H.centered x, dist_zero_right]
    norm_num
    exact (H.fit x (H.target x hy)).1
  · rw [H.centered x]
    intro z hz
    rw [mem_ball, dist_zero_right] at hz
    norm_num at hz
    have hp := H.radius
    have hs := H.source x (show z ∈ ball 0 (4*ρ) by
      rw [mem_ball,dist_zero_right]; linarith)
    refine ⟨c x z, ?_, (c x).left_inv hs⟩
    have h := (H.param x).dist_le_mul _ hs _ (H.origin x)
    rw [H.center x,dist_zero_right] at h
    norm_num at h
    exact mem_ball.mpr (by linarith)
  · filter_upwards [ae_restrict_mem ht] with z hz
    obtain ⟨y,hy,rfl⟩ := hz
    simpa [ENNReal.ofReal_pow (by norm_num : 0 ≤ (8/9 : ℝ)),
      ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 9)] using (H.density_bounds hd x ((c x).map_target (H.target x hy))).1
  · filter_upwards [ae_restrict_mem ht] with z hz
    obtain ⟨y,hy,rfl⟩ := hz
    simpa [ENNReal.ofReal_pow (by norm_num : 0 ≤ (9/8 : ℝ)),
      ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 8)] using (H.density_bounds hd x ((c x).map_target (H.target x hy))).2

end NormalizedCharts
end OneSided
