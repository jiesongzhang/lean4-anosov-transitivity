module
public import PaperLib.Analysis.LectureErgodicTransformations.PointwiseErgodic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Dynamics.Ergodic.Conservative
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Tempered growth from a one-sided ratio bound

A measurable nonnegative function with a bounded upper increment has
integrable increments even if the function itself has infinite integral.
Apply Birkhoff to the increment and identify the limit by recurrence.
For an invertible map the reverse increment is the negative of a translate
of the forward one. This gives a common exponential envelope in both
directions, with arbitrarily small positive exponent.
-/

@[expose] public section

open Set Function Filter MeasureTheory Topology Real
open scoped ENNReal

namespace OneSided

section Increment

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {T : X → X} {u : X → ℝ}

/-- For a nonnegative observable with increments bounded above, truncate
the observable. The nonnegative deficits below the upper bound all have
the same integral, so Fatou gives integrability of the limiting deficit. -/
theorem integrable_increment_of_le (hT : MeasurePreserving T μ μ)
    (hu : Measurable u) (hu0 : ∀ᵐ x ∂μ, 0 ≤ u x) {A : ℝ} (hA : 0 ≤ A)
    (hstep : ∀ᵐ x ∂μ, u (T x) - u x ≤ A) :
    Integrable (u ∘ T - u) μ := by
  let v (n : ℕ) (x : X) := min (u x) (n : ℝ)
  let d (n : ℕ) (x : X) := A - (v n (T x) - v n x)
  have vm (n : ℕ) : Measurable (v n) := hu.min measurable_const
  have vi (n : ℕ) : Integrable (v n) μ := by
    apply Integrable.of_bound (vm n).aestronglyMeasurable n
    filter_upwards [hu0] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ v n x from le_min hx (Nat.cast_nonneg _))]
    exact min_le_right _ _
  have dm (n : ℕ) : Measurable (d n) :=
    measurable_const.sub (((vm n).comp hT.measurable).sub (vm n))
  have d0 (n : ℕ) : 0 ≤ᵐ[μ] d n := by
    filter_upwards [hstep] with x hx
    change 0 ≤ A - (min (u (T x)) (n : ℝ) - min (u x) (n : ℝ))
    rcases le_total (u x) (n : ℝ) with h | h
    · rw [min_eq_left h]
      linarith [min_le_left (u (T x)) (n : ℝ)]
    · rw [min_eq_right h]
      linarith [min_le_right (u (T x)) (n : ℝ)]
  have di (n : ℕ) : ∫⁻ x, ENNReal.ofReal (d n x) ∂μ =
      ENNReal.ofReal (∫ _ : X, A ∂μ) := by
    have hvT := hT.integrable_comp_of_integrable (vi n)
    have hv : ∫ x, (v n ∘ T) x ∂μ = ∫ x, v n x ∂μ := by
      simp only [comp_apply]
      rw [← integral_map hT.aemeasurable (vm n).aestronglyMeasurable, hT.map_eq]
    have hh : Integrable (d n) μ := (integrable_const A).sub (hvT.sub (vi n))
    rw [← ofReal_integral_eq_lintegral_ofReal hh (d0 n)]
    apply congrArg ENNReal.ofReal
    refine (integral_sub (integrable_const A) (hvT.sub (vi n))).trans ?_
    simp only [Pi.sub_apply, integral_sub hvT (vi n), hv, sub_self, sub_zero]
  let D := fun x => A - (u (T x) - u x)
  have hD : Integrable D μ := by
    have hnonneg : 0 ≤ᵐ[μ] D := hstep.mono fun _ hx => sub_nonneg.mpr hx
    refine ⟨(measurable_const.sub ((hu.comp hT.measurable).sub hu)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hnonneg).mpr ?_⟩
    have lim (x : X) : liminf (fun n => ENNReal.ofReal (d n x)) atTop = ENNReal.ofReal (D x) := by
      apply Tendsto.liminf_eq
      apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (u (T x))),
        tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (u x))] with n h₁ h₂
      simp only [d, v, D, min_eq_left h₁, min_eq_left h₂]
    rw [← lintegral_congr lim]
    apply lt_of_le_of_lt (lintegral_liminf_le fun n => (dm n).ennreal_ofReal)
    simp_rw [di, liminf_const]
    exact ENNReal.ofReal_lt_top
  have h := (integrable_const A).sub hD
  simpa only [D, sub_sub_cancel, Pi.sub_def, comp_def] using h

/-- An integrable coboundary has time average zero almost everywhere,
even when its transfer function is only measurable. -/
theorem ae_sublinear_of_integrable_increment (hT : MeasurePreserving T μ μ)
    (hu : Measurable u) (hinc : Integrable (u ∘ T - u) μ) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => u (T^[n] x) / (n : ℝ)) atTop (𝓝 0) := by
  have hrec : ∀ᵐ x ∂μ, ∀ m : ℕ, |u x| ≤ m →
      ∃ᶠ n : ℕ in atTop, |u (T^[n] x)| ≤ m :=
    ae_all_iff.mpr fun m => hT.conservative.ae_mem_imp_frequently_image_mem
      (s := {x | |u x| ≤ (m : ℝ)}) (measurableSet_le (continuous_abs.measurable.comp hu) measurable_const).nullMeasurableSet
  filter_upwards [hT.ae_tendsto_birkhoffAverage_condExp hinc, hrec] with x hlim hx
  have heq (n : ℕ) : birkhoffAverage ℝ T (u ∘ T - u) n x + u x / n =
      u (T^[n] x) / n := by
    rw [birkhoffAverage_sub_apply, birkhoffAverage_comp_apply,
      birkhoffAverage_apply_sub_birkhoffAverage, smul_eq_mul, div_eq_inv_mul,
      div_eq_inv_mul, mul_sub, sub_add_cancel]
  have hl := hlim.add (show Tendsto (fun n : ℕ => u x / n) atTop (𝓝 0) from
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  simp only [heq, add_zero] at hl
  obtain ⟨m,hm⟩ := exists_nat_ge |u x|
  have hzero := le_of_tendsto_of_tendsto_of_frequently hl.abs
    (show Tendsto (fun n : ℕ => (m : ℝ) / n) atTop (𝓝 0) from
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    ((hx m hm).mono fun n h => by
      rw [abs_div, abs_of_nonneg (show (0 : ℝ) ≤ n from Nat.cast_nonneg n)]
      exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _))
  rwa [abs_nonpos_iff.mp hzero] at hl

end Increment

section Envelope

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
  {g : M ≃ₜ M} {μ : Measure M} [IsFiniteMeasure μ] {b : M → ℝ} {H q : ℝ}

/-- One upper ratio estimate suffices to obtain a single full-measure set
on which both logarithmic growth rates vanish. -/
theorem ae_log_sublinear (hg : MeasurePreserving g μ μ) (hb : Measurable b)
    (hb1 : ∀ᵐ x ∂μ, 1 ≤ b x) (hH : 1 ≤ H) (hstep : ∀ᵐ x ∂μ, b (g x) ≤ H * b x) :
    ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => log (b (g^[n] x)) / n) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => log (b (g.symm^[n] x)) / n) atTop (𝓝 0) := by
  have hback : MeasurePreserving g.symm μ μ := hg.symm g.toMeasurableEquiv
  let u := fun x => log (b x)
  have hu : Measurable u := hb.log
  have hinc : Integrable (u ∘ g - u) μ := by
    apply integrable_increment_of_le hg hu (hb1.mono fun _ hx => log_nonneg hx) (log_nonneg hH)
    filter_upwards [hstep, hb1, hg.quasiMeasurePreserving.ae hb1] with x hx hx1 hx2
    have h := log_le_log (zero_lt_one.trans_le hx2) hx
    rw [log_mul (zero_lt_one.trans_le hH).ne' (zero_lt_one.trans_le hx1).ne'] at h
    exact sub_le_iff_le_add.mpr h
  have hrev : Integrable (u ∘ g.symm - u) μ := by
    have h := (hback.integrable_comp_of_integrable hinc).neg
    simpa only [comp_def, Pi.sub_def, Pi.neg_def, g.apply_symm_apply, neg_sub] using h
  exact (ae_sublinear_of_integrable_increment hg hu hinc).and
    (ae_sublinear_of_integrable_increment hback hu hrev)

/-- A scalar sequence with vanishing logarithmic growth admits a
geometric envelope for all times, including time zero. -/
theorem exists_geometric_bound {a : ℕ → ℝ}
    (h : Tendsto (fun n : ℕ => log (a n) / n) atTop (𝓝 0)) (hq : 1 < q) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ n : ℕ, a n ≤ R * q ^ n := by
  have hq0 := zero_lt_one.trans hq
  have he : ∀ᶠ n : ℕ in atTop, a n / q ^ n ≤ 1 := by
    filter_upwards [h.eventually (gt_mem_nhds (log_pos hq)), eventually_gt_atTop 0] with n hn hn0
    rw [div_le_one (pow_pos hq0 n)]
    by_cases ha : 0 < a n
    · have hlog := (div_lt_iff₀ (Nat.cast_pos.mpr hn0 : (0 : ℝ) < n)).mp hn
      rw [mul_comm, ← log_pow] at hlog
      exact ((log_lt_log_iff ha (pow_pos hq0 n)).mp hlog).le
    · exact (le_of_not_gt ha).trans (pow_pos hq0 n).le
  obtain ⟨R,hR⟩ := (isBoundedUnder_of_eventually_le he).bddAbove_range
  refine ⟨max 1 R, le_max_left _ _, fun n => (div_le_iff₀ (pow_pos hq0 n)).mp ?_⟩
  exact (hR (mem_range_self n)).trans (le_max_right _ _)

/-- Two-sided tempering for a measurable function of at most bounded
forward ratio. Neither ergodicity nor integrability of its logarithm
is required. -/
theorem ae_tempered (hg : MeasurePreserving g μ μ) (hb : Measurable b)
    (hb1 : ∀ᵐ x ∂μ, 1 ≤ b x) (hH : 1 ≤ H) (hstep : ∀ᵐ x ∂μ, b (g x) ≤ H * b x)
    (hq : 1 < q) :
    ∀ᵐ x ∂μ, ∃ R : ℝ, 1 ≤ R ∧ ∀ n : ℕ,
      b (g^[n] x) ≤ R * q ^ n ∧ b (g.symm^[n] x) ≤ R * q ^ n := by
  filter_upwards [ae_log_sublinear hg hb hb1 hH hstep] with x hx
  obtain ⟨R,hR,hr⟩ := exists_geometric_bound (a := fun n => b (g^[n] x)) hx.1 hq
  obtain ⟨S,_,hs⟩ := exists_geometric_bound (a := fun n => b (g.symm^[n] x)) hx.2 hq
  refine ⟨max R S, hR.trans (le_max_left _ _), fun n => ?_⟩
  have hpow := pow_nonneg (zero_le_one.trans hq.le) n
  exact ⟨(hr n).trans (mul_le_mul_of_nonneg_right (le_max_left R S) hpow),
    (hs n).trans (mul_le_mul_of_nonneg_right (le_max_right R S) hpow)⟩

end Envelope
end OneSided
