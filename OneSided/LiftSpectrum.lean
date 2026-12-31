module

public import OneSided.IntegralLift
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# The roots of the characteristic polynomial of the integer matrix

The real equations in the classification record are equivalent to the
ordinary complex eigenvector equation for the same integer lift.
-/

@[expose] public section
open Matrix Module
namespace OneSided

variable {n : ℕ} (B : Matrix (Fin n) (Fin n) ℤ)

private theorem matrix_re (v : Fin n → ℂ) (i : Fin n) :
    ((B.map (Int.castRingHom ℂ) *ᵥ v) i).re =
    (B.map (Int.castRingHom ℝ) *ᵥ (fun j ↦ (v j).re)) i := by
  simp [mulVec, dotProduct, Complex.mul_re]

private theorem matrix_im (v : Fin n → ℂ) (i : Fin n) :
    ((B.map (Int.castRingHom ℂ) *ᵥ v) i).im =
    (B.map (Int.castRingHom ℝ) *ᵥ (fun j ↦ (v j).im)) i := by
  simp [mulVec, dotProduct, Complex.mul_im]

theorem isRoot_integer_iff (L : End ℝ (RealCoords n))
    (h : B.map (Int.castRingHom ℝ) = LinearMap.toMatrix' L) (z : ℂ) :
    (B.charpoly.map (Int.castRingHom ℂ)).IsRoot z ↔ RealEigenvalue L z := by
  rw [← Matrix.charpoly_map, ← Matrix.charpoly_toLin', ← End.hasEigenvalue_iff_isRoot_charpoly]
  constructor
  · intro hz
    obtain ⟨v,hv⟩ := hz.exists_hasEigenvector
    have he : B.map (Int.castRingHom ℂ) *ᵥ v = z • v := hv.apply_eq_smul
    refine ⟨fun j ↦ (v j).re, fun j ↦ (v j).im, ?_, ?_, ?_⟩
    · by_contra! h0
      exact hv.2 (funext fun i ↦ Complex.ext (congrFun h0.1 i) (congrFun h0.2 i))
    · funext i
      have hr := matrix_re B v i
      rw [he, h, LinearMap.toMatrix'_mulVec] at hr
      exact hr.symm.trans (Complex.mul_re _ _)
    · funext i
      have hi := matrix_im B v i
      rw [he, h, LinearMap.toMatrix'_mulVec] at hi
      simpa [Complex.mul_im, add_comm] using hi.symm
  · rintro ⟨x,y,hne,hx,hy⟩
    let v : Fin n → ℂ := fun i ↦ ⟨x i, y i⟩
    apply End.hasEigenvalue_of_hasEigenvector (x := v)
    refine ⟨End.mem_eigenspace_iff.mpr ?_, ?_⟩
    · funext i
      rw [Matrix.toLin'_apply]
      apply Complex.ext
      · rw [matrix_re, h, LinearMap.toMatrix'_mulVec]
        change L x i = (z * v i).re
        rw [hx, Complex.mul_re]
        rfl
      · rw [matrix_im, h, LinearMap.toMatrix'_mulVec]
        change L y i = (z * v i).im
        rw [hy, Complex.mul_im, add_comm]
        rfl
    · intro h0
      exact hne.elim (fun hx ↦ hx (funext fun i ↦ congrArg Complex.re (congrFun h0 i)))
        (fun hy ↦ hy (funext fun i ↦ congrArg Complex.im (congrFun h0 i)))

namespace TorusClassification
variable {X : Type*} [TopologicalSpace X] {f : X → X}
    {Δ : Type*} [Group Δ] {r : ℝ} (C : TorusClassification f n Δ r)

/-- The *same* integral matrix gives the dynamics and the spectral dichotomy. -/
theorem integer_spectrum :
    ∃ A : (Matrix (Fin n) (Fin n) ℤ)ˣ,
      (∀ x : RealCoords n, C.toral (modOne x) =
        modOne (A.val.map (Int.castRingHom ℝ) *ᵥ x)) ∧
      ∀ z : ℂ, (A.val.charpoly.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ = r ∨ 1 < ‖z‖ := by
  obtain ⟨A,hA,-⟩ := integral_lift_matrix C.lift C.integral
  refine ⟨A, fun x ↦ ?_, fun z hz ↦ ?_⟩
  · rw [C.linear_lift, hA, LinearMap.toMatrix'_mulVec]
    rfl
  · have he := (isRoot_integer_iff _ _ hA z).mp hz
    exact (lt_or_gt_of_ne (C.hyperbolic z he)).imp (C.stable z he) id

end TorusClassification
end OneSided
