module

public import OneSided.TorusProjection
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The matrix and fixed point of the quotient model

The integer lattice is preserved in both directions. Choosing the columns
of a matrix and its inverse on the standard basis therefore gives an element
of GL(n, ℤ) itself.
-/

@[expose] public section
open Matrix
namespace OneSided

variable {n : ℕ}

private theorem matrix_columns (L : Module.End ℝ (RealCoords n))
    (h : ∀ x, IntegerPoint x → IntegerPoint (L x)) :
    ∃ B : Matrix (Fin n) (Fin n) ℤ, B.map (Int.castRingHom ℝ) = LinearMap.toMatrix' L := by
  have hm (i j : Fin n) : ∃ k : ℤ, (k : ℝ) = L (Pi.single j 1) i := by
    apply h
    intro t
    refine ⟨if t = j then 1 else 0, ?_⟩
    simp [Pi.single_apply]
  choose b hb using hm
  exact ⟨Matrix.of b, Matrix.ext fun i j ↦ hb i j⟩

private theorem integer_matrix_product {A B : Matrix (Fin n) (Fin n) ℤ}
    {L J : Module.End ℝ (RealCoords n)}
    (ha : A.map (Int.castRingHom ℝ) = LinearMap.toMatrix' L)
    (hb : B.map (Int.castRingHom ℝ) = LinearMap.toMatrix' J)
    (h : ∀ x, L (J x) = x) :
    A * B = 1 := by
  have hinj : Function.Injective (Int.castRingHom ℝ) := Int.cast_injective
  apply Matrix.map_injective hinj
  dsimp only
  rw [Matrix.map_mul, ha, hb, ← LinearMap.toMatrix'_mul, show L * J = 1 from LinearMap.ext h,
    LinearMap.toMatrix'_one, Matrix.map_one _ (map_zero _) (map_one _)]

theorem integral_lift_matrix (L : RealCoords n ≃L[ℝ] RealCoords n)
    (h : ∀ x, IntegerPoint (L x) ↔ IntegerPoint x) :
    ∃ B : (Matrix (Fin n) (Fin n) ℤ)ˣ,
      B.val.map (Int.castRingHom ℝ) = LinearMap.toMatrix' L.toLinearEquiv.toLinearMap ∧
      B.inv.map (Int.castRingHom ℝ) = LinearMap.toMatrix' L.symm.toLinearEquiv.toLinearMap := by
  obtain ⟨A, ha⟩ := matrix_columns L.toLinearEquiv.toLinearMap (fun x ↦ (h x).mpr)
  obtain ⟨B, hb⟩ := matrix_columns L.symm.toLinearEquiv.toLinearMap (fun x hx ↦
    (h (L.symm x)).mp (by simpa))
  exact ⟨⟨A, B, integer_matrix_product ha hb L.apply_symm_apply,
    integer_matrix_product hb ha L.symm_apply_apply⟩, ha, hb⟩

namespace TorusClassification

variable {X : Type*} [TopologicalSpace X] {f : X → X}
    {Δ : Type*} [Group Δ] {r : ℝ} (C : TorusClassification f n Δ r)

theorem fixedPoint : f (C.project 0) = C.project 0 :=
  (C.intertwines 0).symm.trans (congrArg C.project (map_zero C.automorphism))

theorem matrix :
    ∃ B : (Matrix (Fin n) (Fin n) ℤ)ˣ, ∀ x : RealCoords n,
      C.toral (modOne x) = modOne (B.val.map (Int.castRingHom ℝ) *ᵥ x) := by
  obtain ⟨B,hB,-⟩ := integral_lift_matrix C.lift C.integral
  refine ⟨B, fun x ↦ ?_⟩
  rw [C.linear_lift, hB, LinearMap.toMatrix'_mulVec]
  rfl

end TorusClassification
end OneSided
