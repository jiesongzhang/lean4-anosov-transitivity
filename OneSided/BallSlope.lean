module

public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Finite differences on an ambient ball

Rademacher's theorem is applied with respect to Haar measure. There
is no need to restrict a null set to a prescribed line segment.
-/

@[expose] public section
open Filter Function Metric Set MeasureTheory
open scoped NNReal Topology
namespace OneSided.BallPoincare

variable {E : Type*} [NormedAddCommGroup E]
  {f : E → ℝ} {K : ℝ≥0} {h : ℝ}

noncomputable def oscillation (f : E → ℝ) (h : ℝ) (x : E) : ℝ :=
  sSup ((fun v => dist (f (x+v)) (f x) / h) '' closedBall 0 h)

theorem bounded (hf : LipschitzWith K f) (hh : 0 < h) (x : E) :
    (K : ℝ) ∈ upperBounds ((fun v => dist (f (x+v)) (f x) / h) '' closedBall 0 h) := by
  rintro _ ⟨v,hv,rfl⟩
  apply (div_le_iff₀ hh).mpr
  apply (hf.dist_le_mul _ _).trans
  exact mul_le_mul_of_nonneg_left (by simpa using mem_closedBall.mp hv) K.coe_nonneg

theorem osc_upper (hf : LipschitzWith K f) (hh : 0 < h) (x : E) :
    oscillation f h x ≤ K :=
  csSup_le ((nonempty_closedBall.mpr hh.le).image _) (bounded hf hh x)

theorem diff_le (hf : LipschitzWith K f) (hh : 0 < h) {x y : E} (hxy : dist y x ≤ h) :
    dist (f y) (f x) ≤ h * oscillation f h x := by
  rw [mul_comm,← div_le_iff₀ hh]
  refine le_csSup ⟨_,bounded hf hh x⟩ ⟨y-x,?_,?_⟩
  · rwa [mem_closedBall,dist_zero_right,← dist_eq_norm]
  · simp only [add_sub_cancel]

theorem osc_nonneg (hf : LipschitzWith K f) (hh : 0 < h) (x : E) :
    0 ≤ oscillation f h x := by
  have hd := diff_le hf hh (x := x) (y := x) ((dist_self _).trans_le hh.le)
  exact nonneg_of_mul_nonneg_right (dist_nonneg.trans hd) hh

variable [NormedSpace ℝ E]

theorem upper_at (x : E) (hf : DifferentiableAt ℝ f x) {a : ℝ}
    (ha : ‖fderiv ℝ f x‖ < a) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), oscillation f t x ≤ a := by
  have hu := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hf.hasFDerivAt).def (sub_pos.mpr ha)
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp hu
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with t ht hsmall
  have ht' : 0 < t := ht
  apply csSup_le ((nonempty_closedBall.mpr ht'.le).image _)
  rintro _ ⟨w,hw,rfl⟩
  have he : ‖f (x+w) - f x - fderiv ℝ f x w‖ ≤ (a - ‖fderiv ℝ f x‖) * ‖w‖ :=
    hb (mem_ball.mpr ((mem_closedBall.mp hw).trans_lt hsmall))
  have hnorm : ‖w‖ ≤ t := by simpa using mem_closedBall.mp hw
  apply (div_le_iff₀ ht').mpr
  rw [dist_eq_norm]
  calc
    _ ≤ ‖f (x+w) - f x - fderiv ℝ f x w‖ + ‖fderiv ℝ f x w‖ := by
      rw [add_comm (‖f (x+w) - f x - fderiv ℝ f x w‖)]
      exact norm_le_insert' _ _
    _ ≤ (a - ‖fderiv ℝ f x‖) * ‖w‖ + ‖fderiv ℝ f x‖ * ‖w‖ :=
      add_le_add he ((fderiv ℝ f x).le_opNorm w)
    _ = a * ‖w‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hnorm ((norm_nonneg _).trans ha.le)

variable [FiniteDimensional ℝ E]

theorem osc_continuous (hf : LipschitzWith K f) (h : ℝ) : Continuous (oscillation f h) := by
  let _ := FiniteDimensional.proper ℝ E
  exact (isCompact_closedBall (0 : E) h).continuous_sSup
    (f := fun x v => dist (f (x+v)) (f x) / h)
    (((hf.continuous.comp (continuous_fst.add continuous_snd)).dist
      (hf.continuous.comp continuous_fst)).div_const h)

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem integral_osc_le (hf : LipschitzWith K f) (x : E) (r : ℝ)
    {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝[>] 0))
    {D c : ℝ} (hc : 0 ≤ c)
    (hD : ∀ n, D ≤ c * ∫ y in ball x r, oscillation f (t n) y ∂μ) :
    D ≤ c * ∫ y in ball x r, ‖fderiv ℝ f y‖ ∂μ := by
  let m := μ.restrict (ball x r)
  have hm : IsFiniteMeasure m := ⟨by
    simp only [m, Measure.restrict_apply_univ]
    exact measure_ball_lt_top⟩
  let F (n : ℕ) (y : E) := max ‖fderiv ℝ f y‖ (oscillation f (t n) y)
  have hm' (n : ℕ) : Measurable (F n) :=
    (measurable_fderiv ℝ f).norm.max (osc_continuous hf (t n)).measurable
  have hpos : ∀ᶠ n in atTop, 0 < t n := ht.eventually self_mem_nhdsWithin
  have hlim : ∀ᵐ y ∂m, Tendsto (fun n => F n y) atTop (𝓝 ‖fderiv ℝ f y‖) := by
    filter_upwards [ae_restrict_of_ae (s := ball x r) (hf.ae_differentiableAt (μ := μ))]
      with y hy
    apply tendsto_order.mpr
    refine ⟨fun a ha => Eventually.of_forall fun _ => ha.trans_le (le_max_left _ _),?_⟩
    intro a ha
    obtain ⟨b,hb,hb'⟩ := exists_between ha
    filter_upwards [ht.eventually (upper_at y hy hb)] with n hn
    exact max_lt ha (hn.trans_lt hb')
  have hb : ∀ᶠ n in atTop, ∀ᵐ y ∂m, ‖F n y‖ ≤ K := by
    filter_upwards [hpos] with n hn
    exact Eventually.of_forall fun y => by
      dsimp only [F]
      rw [Real.norm_of_nonneg ((norm_nonneg _).trans (le_max_left _ _))]
      exact max_le (norm_fderiv_le_of_lipschitz ℝ hf) (osc_upper hf hn y)
  have hconv : Tendsto (fun n => ∫ y, F n y ∂m) atTop
      (𝓝 (∫ y, ‖fderiv ℝ f y‖ ∂m)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ => (K : ℝ))
      (Eventually.of_forall fun n => (hm' n).aestronglyMeasurable)
      hb (integrable_const _) hlim
  apply ge_of_tendsto (hconv.const_mul c)
  filter_upwards [hpos,hb] with n hn hn'
  have hF : Integrable (F n) m :=
    (integrable_const (μ := m) (K : ℝ)).mono' (hm' n).aestronglyMeasurable hn'
  have ho : Integrable (oscillation f (t n)) m := hF.mono'
    (osc_continuous hf _).aestronglyMeasurable (Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (osc_nonneg hf hn _)]
      exact le_max_right _ _)
  exact (hD n).trans (mul_le_mul_of_nonneg_left
    (integral_mono ho hF fun _ => le_max_right _ _) hc)

end OneSided.BallPoincare
