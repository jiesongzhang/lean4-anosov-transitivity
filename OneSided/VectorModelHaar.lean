module

public import OneSided.VectorModelJacobian
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Haar volume in exponential coordinates

Translate each measurable set in the linear coordinates and apply the
change of variables theorem. No normalization of Haar measure is needed.
-/

@[expose] public section
noncomputable section

namespace OneSided.LogCoordinates
open Module MeasureTheory Set

variable {W S : Type*} [NormedAddCommGroup W]
  [Group S] [TopologicalSpace S] (Exp : W ≃ₜ S)

/-- Group multiplication in a global exponential chart. -/
def law (u : W × W) := Exp.symm (Exp u.1 * Exp u.2)

@[simp] theorem exp_law (x y : W) : Exp (law Exp (x, y)) = Exp x * Exp y :=
  Exp.apply_symm_apply _

variable [NormedSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
  [MeasurableSpace S] [BorelSpace S] [ContinuousMul S]

/-- In coordinates in which conjugation is unipotent, the pushforward
of any additive Haar measure is a multiplicative Haar measure. -/
theorem haar (h0 : Exp 0 = 1) (hd : ∀ x, Exp (x+x) = Exp x * Exp x)
    (hm : ContDiff ℝ 1 (law Exp))
    (hu : ∀ g : S, ∃ C : End ℝ W, IsNilpotent (C - 1) ∧
      ∀ y, Exp (C y) = g * Exp y * g⁻¹)
    (vol : Measure W) [vol.IsAddHaarMeasure] : (vol.map Exp).IsHaarMeasure := by
  let m := law Exp
  have hl (x : W) : m (x, 0) = x := by simp [m, law, h0]
  have hr (x : W) : m (0, x) = x := by simp [m, law, h0]
  have ha (x y z : W) : m (x, m (y, z)) = m (m (x, y), z) := by simp [m, law, mul_assoc]
  have hs (x : W) : ∃ C : End ℝ W, IsNilpotent (C - 1) ∧
      ∀ y, m (x, y) + m (x, y) = m (x + x, m (C y, y)) := by
    obtain ⟨C, hC, he⟩ := hu (Exp x)⁻¹
    refine ⟨C, hC, fun y => Exp.injective ?_⟩
    simp [m, hd, he, mul_assoc]
  have hdet := leftDerivative_det m hm hl hr ha hs
  have : IsFiniteMeasureOnCompacts (vol.map Exp) := Measure.IsFiniteMeasureOnCompacts.map vol Exp
  have : (vol.map Exp).IsOpenPosMeasure := Exp.continuous.isOpenPosMeasure_map Exp.surjective
  have : (vol.map Exp).IsMulLeftInvariant := by
    constructor
    intro g
    ext s hs'
    let x := Exp.symm g⁻¹
    let f (y : W) := m (x, y)
    have hf (y : W) : Exp (f y) = g⁻¹ * Exp y := by simp [f, m, x]
    have hi : Function.Injective f := by
      intro y z he
      exact Exp.injective (mul_left_cancel ((hf y).symm.trans ((congrArg Exp he).trans (hf z))))
    have he : Exp ⁻¹' ((fun y => g * y) ⁻¹' s) = f '' (Exp ⁻¹' s) := by
      ext y
      constructor
      · intro hy
        refine ⟨Exp.symm (g * Exp y), ?_, Exp.injective ?_⟩
        · simpa only [mem_preimage, Homeomorph.apply_symm_apply] using hy
        · simp [hf]
      · rintro ⟨z, hz, rfl⟩
        simpa only [mem_preimage, hf, mul_inv_cancel_left] using hz
    have hg : Measurable (fun y => g * y) := (continuous_const.mul continuous_id).measurable
    rw [Measure.map_apply hg hs', Measure.map_apply Exp.measurable (hg hs'),
      Measure.map_apply Exp.measurable hs', he]
    have hchange := lintegral_abs_det_fderiv_eq_addHaar_image vol (Exp.measurable hs')
      (fun y _ => (has_leftDerivative m hm x y).hasFDerivWithinAt) hi.injOn
    simpa only [hdet, abs_one, ENNReal.ofReal_one, setLIntegral_one] using hchange.symm
  exact ⟨⟩

end OneSided.LogCoordinates
