module

public import OneSided.Cone
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

/-!
# The norm of the conjugation action

On the space of bounded endomorphisms of a real normed space,
conjugation by an automorphism has operator norm equal to the product
of the norms of that automorphism and its inverse. Rank-one operators
give the lower bound without assuming that either norm is attained.
-/

@[expose] public section

noncomputable section

namespace OneSided

open ContinuousLinearMap

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Conjugation as a bounded linear operator on endomorphisms. -/
def adOp (A : E ≃L[ℝ] E) : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
  (compL ℝ E E E A.toContinuousLinearMap).comp
    ((compL ℝ E E E).flip A.symm.toContinuousLinearMap)

theorem adOp_apply (A : E ≃L[ℝ] E) (Z : E →L[ℝ] E) :
    adOp A Z = Ad A Z := rfl

theorem adOp_left (A : E ≃L[ℝ] E) (Z : E →L[ℝ] E) :
    adOp A.symm (adOp A Z) = Z := by
  ext x
  change A.symm (A (Z (A.symm (A x)))) = Z x
  rw [A.symm_apply_apply, A.symm_apply_apply]

theorem adOp_right (A : E ≃L[ℝ] E) (Z : E →L[ℝ] E) :
    adOp A (adOp A.symm Z) = Z :=
  adOp_left A.symm Z

private theorem mul_norm_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (T : E →L[ℝ] E)
    (h : ∀ x, a * ‖T x‖ ≤ b * ‖x‖) : a * ‖T‖ ≤ b := by
  have hT : ‖a • T‖ ≤ b := by
    apply opNorm_le_bound _ hb
    intro x
    rw [smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]
    exact h x
  rwa [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha] at hT

/-- Exact operator norm, including the case of a trivial space. -/
theorem adOp_norm (A : E ≃L[ℝ] E) : ‖adOp A‖ = distortion A := by
  apply le_antisymm
  · exact opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_Ad_le A)
  unfold distortion
  refine mul_norm_le (norm_nonneg A.toContinuousLinearMap) (norm_nonneg (adOp A))
    A.symm.toContinuousLinearMap ?_
  intro x
  rw [mul_comm ‖A.toContinuousLinearMap‖]
  refine mul_norm_le (norm_nonneg (A.symm x)) (mul_nonneg (norm_nonneg (adOp A)) (norm_nonneg x))
    A.toContinuousLinearMap ?_
  intro y
  obtain ⟨φ,hφ,hx⟩ := exists_dual_vector'' ℝ (A.symm x)
  have hz : ‖φ.smulRight y‖ ≤ ‖y‖ := by
    rw [norm_smulRight_apply]
    exact mul_le_of_le_one_left (norm_nonneg _) hφ
  calc
    _ = ‖(adOp A (φ.smulRight y)) x‖ := by
      change ‖A.symm x‖ * ‖A y‖ = ‖A (φ (A.symm x) • y)‖
      rw [map_smul, norm_smul, hx, norm_algebraMap', norm_norm]
    _ ≤ ‖adOp A (φ.smulRight y)‖ * ‖x‖ := le_opNorm _ _
    _ ≤ (‖adOp A‖ * ‖y‖) * ‖x‖ :=
      mul_le_mul_of_nonneg_right (((adOp A).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hz (norm_nonneg _))) (norm_nonneg _)
    _ = _ := mul_right_comm _ _ _

/-- Measurability of conjugation in finite-dimensional coordinates. -/
theorem measurable_adOp [FiniteDimensional ℝ E] {M : Type*} [MeasurableSpace M]
    {F : M → E ≃L[ℝ] E} (hf : Measurable fun x => (F x).toContinuousLinearMap)
    (hi : Measurable fun x => (F x).symm.toContinuousLinearMap) :
    Measurable fun x => adOp (F x) := by
  let L := compL ℝ E E E
  have h : Continuous fun p : (E →L[ℝ] E) × (E →L[ℝ] E) => (L p.1).comp (L.flip p.2) :=
    (L.continuous.comp continuous_fst).clm_comp (L.flip.continuous.comp continuous_snd)
  exact h.measurable.comp (hf.prodMk hi)

end OneSided
