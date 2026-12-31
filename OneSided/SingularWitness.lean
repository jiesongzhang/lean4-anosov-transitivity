module

public import Mathlib.Analysis.InnerProductSpace.NormDet

/-!
# Singular values for a Euclidean chart

Diagonalize the positive operator `T* T`. A unit eigenvector gives the
upper speed estimate. Parseval's identity on the same eigenbasis proves
that the smallest singular value is the reciprocal inverse norm.
-/

@[expose] public section

open scoped RealInnerProductSpace
namespace OneSided

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem singular_basis_norm (T : E →ₗ[ℝ] E) {d : ℕ}
    (hd : Module.finrank ℝ E = d) (i : Fin d) :
    ‖T (T.isSymmetric_adjoint_comp_self.eigenvectorBasis hd i)‖ = T.singularValues i := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (T.singularValues_nonneg _), ← real_inner_self_eq_norm_sq,
    ← T.adjoint_inner_left, ← LinearMap.comp_apply,
    T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis, T.sq_singularValues_fin hd i]
  simp only [RCLike.ofReal_real_eq_id, id_eq, real_inner_smul_left, real_inner_self_eq_norm_sq,
    OrthonormalBasis.norm_eq_one, one_pow, mul_one]

private theorem singular_min_bound (T : E →ₗ[ℝ] E) {d : ℕ} (hd : Module.finrank ℝ E = d)
    {s : ℝ} (hs : ∀ i : Fin d, s ≤ T.singularValues i) (hs₀ : 0 ≤ s) (x : E) :
    s * ‖x‖ ≤ ‖T x‖ := by
  let b := T.isSymmetric_adjoint_comp_self.eigenvectorBasis hd
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow, ← b.sum_sq_norm_inner_left, Finset.mul_sum, ← real_inner_self_eq_norm_sq,
    ← T.adjoint_inner_left, ← LinearMap.comp_apply, ← b.sum_inner_mul_inner]
  apply Finset.sum_le_sum
  intro i _
  have he : ⟪(T.adjoint ∘ₗ T) x, b i⟫ = T.singularValues i ^ 2 * ⟪x,b i⟫ := by
    rw [T.isSymmetric_adjoint_comp_self x (b i)]
    unfold b
    rw [T.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis, T.sq_singularValues_fin hd i,
      RCLike.ofReal_real_eq_id, id_eq, real_inner_smul_right]
  rw [he, real_inner_comm x (b i), mul_assoc, ← sq, Real.norm_eq_abs, sq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs₀ (hs i) 2) (sq_nonneg _)

/-- The witnesses are Mathlib's singular values indexed by the actual rank. -/
theorem singular_witness [Nontrivial E] (T : E ≃L[ℝ] E) {d : ℕ} (hd : Module.finrank ℝ E = d) :
    ∃ s : Fin d → ℝ, (∀ i, 0 ≤ s i) ∧ (∀ i, s i ≤ ‖T.toContinuousLinearMap‖) ∧
      (∃ i, ‖T.symm.toContinuousLinearMap‖ * s i = 1) ∧
      ∏ i, s i = |T.toContinuousLinearMap.det| := by
  let L := (T : E →ₗ[ℝ] E)
  let b := L.isSymmetric_adjoint_comp_self.eigenvectorBasis hd
  have hnorm (i : Fin d) : ‖T (b i)‖ = L.singularValues i := singular_basis_norm L hd i
  refine ⟨fun i => L.singularValues i, fun i => L.singularValues_nonneg i, ?_, ?_, ?_⟩
  · intro i
    change L.singularValues i ≤ _
    rw [← hnorm i]
    exact (T.toContinuousLinearMap.le_opNorm (b i)).trans_eq (by rw [b.norm_eq_one, mul_one])
  · have hd' : 0 < d := hd ▸ Module.finrank_pos (R := ℝ) (M := E)
    let i : Fin d := ⟨d-1,by omega⟩
    have hmin (j : Fin d) : L.singularValues i ≤ L.singularValues j :=
      L.singularValues_antitone (show j.val ≤ d-1 by omega)
    have h₁ := T.symm.toContinuousLinearMap.le_opNorm (T (b i))
    rw [ContinuousLinearEquiv.coe_coe, T.symm_apply_apply, b.norm_eq_one, hnorm] at h₁
    have hp : 0 < L.singularValues i := by
      rw [← hnorm, norm_pos_iff, map_ne_zero_iff T T.injective]
      exact b.orthonormal.ne_zero i
    refine ⟨i, le_antisymm ?_ h₁⟩
    rw [← le_div_iff₀ hp,one_div]
    apply ContinuousLinearMap.opNorm_le_bound _ (inv_pos.mpr hp).le
    intro x
    rw [inv_mul_eq_div, le_div_iff₀ hp, mul_comm]
    have ha := singular_min_bound L hd hmin hp.le (T.symm x)
    change _ ≤ ‖T (T.symm x)‖ at ha
    rw [T.apply_symm_apply] at ha
    exact ha
  · change _ = |L.det|
    rw [← L.normDet_eq_abs_det, L.normDet_eq_prod_singularValues, hd, ← Fin.prod_univ_eq_prod_range]

end OneSided
