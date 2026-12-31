module

public import OneSided.BallPoincare
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Mul

/-!
# The critical exponent for the mean bound

Jensen's inequality replaces the L¹ norm of the gradient by its
d-energy. At exponent d the radius cancels the scaling of Haar volume.
-/

@[expose] public section
open Metric Set Filter MeasureTheory Module Function
open scoped NNReal ENNReal Topology
namespace OneSided.BallPoincare

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
  [μ.IsAddHaarMeasure] {f : E → ℝ} {K : ℝ≥0} {r C : ℝ} {d : ℕ} {m : ℝ≥0∞}

omit [BorelSpace E] in
theorem mass_pos (x : E) (hr : 0 < r) : 0 < μ.real (ball x r) :=
  ENNReal.toReal_pos (measure_ball_pos μ x hr).ne' measure_ball_lt_top.ne

theorem mass_eq [Nontrivial E] (x : E) (hr : 0 < r) :
    μ.real (ball x r) = r ^ finrank ℝ E * μ.real (ball 0 1) := by
  rw [Measure.real,μ.addHaar_ball x hr.le,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  rfl

theorem grad_int (hf : LipschitzWith K f) (x : E) (r : ℝ) (d : ℕ) :
    IntegrableOn (fun y => ‖fderiv ℝ f y‖ ^ d) (ball x r) μ := by
  have hm : IsFiniteMeasure (μ.restrict (ball x r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  apply (integrable_const ((K : ℝ)^d)).mono'
    (((measurable_fderiv ℝ f).norm.pow_const d).aestronglyMeasurable)
  exact Eventually.of_forall fun y => by
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_fderiv_le_of_lipschitz ℝ hf) _

theorem jensen (hf : LipschitzWith K f) (x : E) (hr : 0 < r) (d : ℕ) :
    μ.real (ball x r) * (⨍ y in ball x r, ‖fderiv ℝ f y‖ ∂μ)^d ≤
      ∫ y in ball x r, ‖fderiv ℝ f y‖ ^ d ∂μ := by
  have hi : IntegrableOn (fun y => ‖fderiv ℝ f y‖) (ball x r) μ := by
    simpa only [pow_one] using grad_int μ hf x r 1
  have hc := (convexOn_pow (𝕜 := ℝ) d).map_set_average_le
    ((continuous_id.pow d).continuousOn) isClosed_Ici (measure_ball_pos μ x hr).ne'
    measure_ball_lt_top.ne (Eventually.of_forall fun y => norm_nonneg (fderiv ℝ f y))
    hi (grad_int μ hf x r d)
  have hm := mass_pos μ x hr
  rw [setAverage_eq μ (fun y => ‖fderiv ℝ f y‖ ^ d),smul_eq_mul] at hc
  exact (le_inv_mul_iff₀ hm).mp hc

noncomputable def criticalConstant (d : ℕ) (C : ℝ) :=
  (2:ℝ)^(d+1) * (C / μ.real (ball 0 1)) ^ (d : ℝ)⁻¹

theorem critical [Nontrivial E] (hf : LipschitzWith K f) (x : E) (hr : 0 < r)
    (hd : finrank ℝ E = d) (hC : 0 ≤ C) (hm : m ≠ ∞)
    (hgrad : (∫⁻ y in ball x r, ENNReal.ofReal (‖fderiv ℝ f y‖ ^ d) ∂μ) ≤
      ENNReal.ofReal C * m) :
    (∫ y in ball x r, |f y - (⨍ z in ball x r, f z ∂μ)| ∂μ) ≤
      μ.real (ball x r) * (criticalConstant μ d C * m.toReal ^ (d : ℝ)⁻¹) := by
  subst d
  let d := finrank ℝ E
  let V := μ.real (ball (0 : E) 1)
  let b := ⨍ y in ball x r, ‖fderiv ℝ f y‖ ∂μ
  have hb : 0 ≤ b := by
    unfold b
    rw [setAverage_eq,smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg) (integral_nonneg fun _ => norm_nonneg _)
  have hV : 0 < V := mass_pos μ 0 zero_lt_one
  have h₀ : 0 < (d : ℝ) := by exact_mod_cast (Module.finrank_pos (R := ℝ) (M := E))
  have he : μ.real (ball x r) * b^d ≤ C * m.toReal := by
    apply (jensen μ hf x hr d).trans
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ => pow_nonneg (norm_nonneg _) _)
      (grad_int μ hf x r d).aestronglyMeasurable]
    apply (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm) hgrad).trans
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hC]
  have hw : r * b ≤ (C/V) ^ (d : ℝ)⁻¹ * m.toReal ^ (d : ℝ)⁻¹ := by
    rw [← Real.mul_rpow (div_nonneg hC hV.le) ENNReal.toReal_nonneg]
    apply (Real.le_rpow_inv_iff_of_pos (mul_nonneg hr.le hb)
      (mul_nonneg (div_nonneg hC hV.le) ENNReal.toReal_nonneg) h₀).mpr
    rw [Real.rpow_natCast,mul_pow,div_mul_eq_mul_div,le_div_iff₀ hV]
    rw [mass_eq μ x hr] at he
    exact (show r^d * b^d * V = r^d * V * b^d by ring).trans_le he
  apply (mean μ hf x hr).trans
  have hb' : (∫ y in ball x r, ‖fderiv ℝ f y‖ ∂μ) = μ.real (ball x r) * b := by
    unfold b
    rw [setAverage_eq,smul_eq_mul,mul_inv_cancel_left₀ (mass_pos μ x hr).ne']
  rw [hb']
  calc
    _ = μ.real (ball x r) * ((2:ℝ)^(d+1) * (r*b)) := by unfold d; ring
    _ ≤ μ.real (ball x r) * ((2:ℝ)^(d+1) * ((C/V) ^ (d : ℝ)⁻¹ * m.toReal ^ (d : ℝ)⁻¹)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (by positivity)) measureReal_nonneg
    _ = _ := by rw [← mul_assoc ((2:ℝ)^(d+1))]; rfl

end OneSided.BallPoincare
