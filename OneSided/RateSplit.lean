module

public import OneSided.Cone
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

/-!
# A measurable splitting with different forward and backward rates

The products in this file act on one normed model space. At a regular point
the two projections split the identity. We only ask for pointwise asymptotic
estimates on the projected vectors. There is no bound on the constants as
the base point varies. The intended model is the space of endomorphisms
with the conjugation action.
-/

@[expose] public section

noncomputable section
open Set Filter MeasureTheory Function
open scoped Topology

namespace OneSided

variable {X M : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Forward product, with the first step at the right end. -/
def travel (g : M → M) (F : M → X →L[ℝ] X) : ℕ → M → X →L[ℝ] X
  | 0, _ => ContinuousLinearMap.id ℝ X
  | n+1, x => (travel g F n (g x)).comp (F x)

variable [FiniteDimensional ℝ X] [MetricSpace M] [MeasurableSpace M] [BorelSpace M]

omit [MetricSpace M] [BorelSpace M] in
theorem measurable_comp_op {F G : M → X →L[ℝ] X} (hf : Measurable F)
    (hg : Measurable G) : Measurable fun x => (F x).comp (G x) := by
  have h : Continuous (fun z : (X →L[ℝ] X) × (X →L[ℝ] X) => z.1.comp z.2) :=
    continuous_fst.clm_comp continuous_snd
  exact h.measurable.comp (hf.prodMk hg)

omit [MetricSpace M] [BorelSpace M] in
theorem measurable_travel {F : M → X →L[ℝ] X} {g : M → M}
    (hg : Measurable g) (hf : Measurable F) (n : ℕ) : Measurable (travel g F n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact measurable_comp_op (ih.comp hg) hf

/-- An invertible measurable generator with a common norm bound in both directions.
The backward generator at y is I (g.symm y). -/
structure LinearData (g : M ≃ₜ M) (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  F : M → X →L[ℝ] X
  I : M → X →L[ℝ] X
  left : ∀ x z, I x (F x z) = z
  right : ∀ x z, F x (I x z) = z
  forward_meas : Measurable F
  inverse_meas : Measurable I
  H : ℝ
  hH : 1 ≤ H
  forward_bound : ∀ x z, ‖F x z‖ ≤ H * ‖z‖
  inverse_bound : ∀ x z, ‖I x z‖ ≤ H * ‖z‖

variable {g : M ≃ₜ M} (D : LinearData g X)

def LinearData.backward (n : ℕ) (x : M) : X →L[ℝ] X :=
  travel g.symm (fun y => D.I (g.symm y)) n x

omit [FiniteDimensional ℝ X] [BorelSpace M] in
theorem LinearData.backward_step (n : ℕ) (x : M) (z : X) :
    D.backward (n+1) (g x) z = D.backward n x (D.I x z) := by
  simp only [backward, travel, ContinuousLinearMap.comp_apply, g.symm_apply_apply]

/-- P is the fast projection, Q the slow projection. The two limits are
pointwise in the vector. Values on an exceptional set may be set to zero. -/
structure RateSplit (μ : Measure M) where
  P : M → X →L[ℝ] X
  Q : M → X →L[ℝ] X
  p_meas : Measurable P
  q_meas : Measurable Q
  r : ℝ
  s : ℝ
  fast : 1 < r
  slow : 0 < s
  gap : s < r
  regular : ∀ᵐ x ∂μ, (∀ z, P x z + Q x z = z) ∧
    (∃ z, z ≠ 0 ∧ Q x z = 0) ∧
    (∀ z, P (g x) (D.F x z) = D.F x (P x z)) ∧
    (∀ z, Q (g x) (D.F x z) = D.F x (Q x z))
  past : ∀ x z, Tendsto (fun n : ℕ => r ^ n * ‖D.backward n x (P x z)‖) atTop (𝓝 0)
  future : ∀ x z, Tendsto (fun n : ℕ => s⁻¹ ^ n * ‖travel g D.F n x (Q x z)‖) atTop (𝓝 0)

namespace RateSplit

variable {D} {μ : Measure M} (R : RateSplit D μ)

def U (n : ℕ) (x : M) : X →L[ℝ] X := (R.r ^ n) • (D.backward n x).comp (R.P x)

def V (n : ℕ) (x : M) : X →L[ℝ] X := (R.s⁻¹ ^ n) • (travel g D.F n x).comp (R.Q x)

theorem meas_U (n : ℕ) : Measurable (R.U n) := by
  have hg := g.symm.continuous.measurable
  exact (measurable_const (a := R.r ^ n)).smul (measurable_comp_op
    (measurable_travel hg (D.inverse_meas.comp hg) n) R.p_meas)

theorem meas_V (n : ℕ) : Measurable (R.V n) :=
  (measurable_const (a := R.s⁻¹ ^ n)).smul (measurable_comp_op
    (measurable_travel g.continuous.measurable D.forward_meas n) R.q_meas)

omit [FiniteDimensional ℝ X] [BorelSpace M] in
theorem past_norm (x : M) (z : X) :
    Tendsto (fun n => ‖R.U n x z‖) atTop (𝓝 0) := by
  simpa only [U, smul_apply, ContinuousLinearMap.comp_apply, norm_smul,
    Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans R.fast.le) _)] using R.past x z

omit [FiniteDimensional ℝ X] [BorelSpace M] in
theorem future_norm (x : M) (z : X) :
    Tendsto (fun n => ‖R.V n x z‖) atTop (𝓝 0) := by
  simpa only [V, smul_apply, ContinuousLinearMap.comp_apply, norm_smul,
    Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr R.slow.le) _)] using R.future x z

omit [FiniteDimensional ℝ X] [BorelSpace M] in
theorem U_step {x : M} (hp : ∀ z, R.P (g x) (D.F x z) = D.F x (R.P x z))
    (n : ℕ) (z : X) : ‖R.U (n+1) (g x) (D.F x z)‖ = R.r * ‖R.U n x z‖ := by
  simp only [U, smul_apply, ContinuousLinearMap.comp_apply, hp,
    D.backward_step, D.left, pow_succ', mul_smul, norm_smul,
    Real.norm_of_nonneg (zero_le_one.trans R.fast.le)]

omit [FiniteDimensional ℝ X] [BorelSpace M] in
theorem V_step {x : M} (hq : ∀ z, R.Q (g x) (D.F x z) = D.F x (R.Q x z))
    (n : ℕ) (z : X) : ‖R.V n (g x) (D.F x z)‖ = R.s * ‖R.V (n+1) x z‖ := by
  simp only [V, smul_apply, ContinuousLinearMap.comp_apply, travel, hq,
    pow_succ', mul_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr R.slow.le)]
  rw [← mul_assoc, mul_inv_cancel₀ R.slow.ne', one_mul]

end RateSplit
end OneSided
