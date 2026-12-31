module

public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Characteristic roots and a real slow direction

Use coordinates in a real basis of the stable Lie algebra. We allow
nonreal eigenvalues and Jordan blocks. A complex eigenvector, normalized
at a nonzero coordinate, has a nonzero real part. Its real part follows
the required upper bound under every inverse iterate.
-/

@[expose] public section

open Function Module Matrix
namespace OneSided.SpectrumBridge

variable {d : ℕ}

/-- The real action in a fixed basis of the stable space. -/
abbrev RealAction (d : ℕ) := (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)

namespace RealAction

variable (A : RealAction d) {σ : Fin d → ℂ}

noncomputable def matrix : Matrix (Fin d) (Fin d) ℂ :=
  Complex.ofRealHom.mapMatrix (LinearMap.toMatrix' (A : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)))

/-- Algebraic multiplicity is part of the spectrum used for volume. -/
def Roots (σ : Fin d → ℂ) : Prop :=
  A.matrix.charpoly.roots = Finset.univ.val.map σ

theorem det_eq (h : A.Roots σ) :
    |LinearMap.det (A : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))| = ∏ i, ‖σ i‖ := by
  let T : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := A
  have hdet : (↑(LinearMap.det T : ℝ) : ℂ) = ∏ i, σ i := by
    calc
      _ = A.matrix.det := by
        change Complex.ofRealHom (LinearMap.det T) = _
        rw [← LinearMap.det_toMatrix',RingHom.map_det]
        rfl
      _ = A.matrix.charpoly.roots.prod := Matrix.det_eq_prod_roots_charpoly _
      _ = _ := by rw [show A.matrix.charpoly.roots = _ from h]; rfl
  simpa only [Complex.norm_real, Real.norm_eq_abs, norm_prod] using congrArg norm hdet

theorem eigenvalue (h : A.Roots σ) (i : Fin d) : Module.End.HasEigenvalue A.matrix.toLin' (σ i) := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin',
    ← Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,
    show A.matrix.charpoly.roots = _ from h]
  exact Multiset.mem_map.mpr ⟨i,Finset.mem_univ i,rfl⟩

theorem real_part (z : Fin d → ℂ) :
    A (fun i => (z i).re) = fun i => (A.matrix.toLin' z i).re := by
  let T : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) := A
  change T _ = _
  rw [← LinearMap.toMatrix'_mulVec T]
  ext i
  simp [matrix, Matrix.mulVec, dotProduct, Complex.re_sum, T, Complex.mul_re]

/-- An exact growth bound, requiring no arbitrarily small loss and no
diagonalizability on the remaining generalized eigenspaces. -/
theorem slow_direction (h : A.Roots σ) (i : Fin d) (hi : 0 < ‖σ i‖) :
    ∃ (v : Fin d → ℝ) (C : ℝ), v ≠ 0 ∧ 0 ≤ C ∧
      ∀ n : ℕ, ‖A.symm^[n] v‖ ≤ ‖σ i‖⁻¹ ^ n * C := by
  obtain ⟨z,hz⟩ := (A.eigenvalue h i).exists_hasEigenvector
  obtain ⟨k,hk⟩ : ∃ k, z k ≠ 0 := by
    by_contra! he
    exact hz.2 (funext he)
  let w := (z k)⁻¹ • z
  let v := fun j => (w j).re
  have hv : v ≠ 0 := by
    intro he
    have hu : w k = 1 := inv_mul_cancel₀ hk
    have hx : (w k).re = 0 := congrFun he k
    simp [hu] at hx
  have hw : A.matrix.toLin' w = σ i • w := by
    unfold w
    rw [map_smul,hz.apply_eq_smul,smul_comm]
  have hσ := norm_pos_iff.mp hi
  have hit (n : ℕ) : A.symm^[n] v = fun j => (((σ i)⁻¹ ^ n • w) j).re := by
    induction n with
    | zero => simp [v]
    | succ n ih =>
      rw [iterate_succ_apply',ih]
      apply A.injective
      rw [A.apply_symm_apply,A.real_part,map_smul,hw,smul_smul ((σ i)⁻¹ ^ (n+1)) (σ i) w,pow_succ,
        mul_assoc,inv_mul_cancel₀ hσ,mul_one]
  refine ⟨v,‖w‖,hv,norm_nonneg _,fun n => ?_⟩
  rw [hit]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  rw [Real.norm_eq_abs]
  apply (Complex.abs_re_le_norm _).trans
  apply (norm_le_pi_norm _ j).trans
  rw [norm_smul,norm_pow,norm_inv]

end RealAction
end OneSided.SpectrumBridge
