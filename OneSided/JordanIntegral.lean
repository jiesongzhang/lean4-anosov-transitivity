module

public import OneSided.JordanLift
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-!
# The integral block matrix and its real action

An element of SL(2,ℤ) induces an integral automorphism on the real
plane. Its upper block extension has determinant one and preserves the
integer lattice in both directions.
-/

@[expose] public section
noncomputable section
namespace OneSided.Jordan
open Matrix

abbrev SL := Matrix.SpecialLinearGroup (Fin 2) ℤ

variable (A : SL)

def realMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  (Int.castRingHom ℝ).mapMatrix (A : Matrix (Fin 2) (Fin 2) ℤ)

def realAction : Plane →ₗ[ℝ] Plane := Matrix.toLpLin 2 2 (realMatrix A)

theorem realAction_mul (B : SL) (x : Plane) :
    realAction (A*B) x = realAction A (realAction B x) := by
  rw [realAction,realMatrix,SpecialLinearGroup.coe_mul,map_mul,toLpLin_mul_same]
  rfl

theorem realAction_one (x : Plane) : realAction 1 x = x := by
  rw [realAction,realMatrix,SpecialLinearGroup.coe_one,map_one,toLpLin_one]
  rfl

def linear : Plane ≃L[ℝ] Plane :=
  LinearEquiv.toContinuousLinearEquiv
    { realAction A with
      invFun := realAction A⁻¹
      left_inv := fun x => by change realAction A⁻¹ (realAction A x) = x; rw [← realAction_mul,inv_mul_cancel,realAction_one]
      right_inv := fun x => by change realAction A (realAction A⁻¹ x) = x; rw [← realAction_mul,mul_inv_cancel,realAction_one] }

theorem linear_apply (x : Plane) (i : Fin 2) :
    linear A x i = (A.val i 0 : ℝ) * x 0 + (A.val i 1 : ℝ) * x 1 := by
  change (realMatrix A *ᵥ x.ofLp) i = _
  rw [mulVec,dotProduct,Fin.sum_univ_two]
  rfl

def matrix : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ :=
  Matrix.fromBlocks A.val 1 0 A.val

theorem matrix_det : (matrix A).det = 1 := by
  rw [matrix,det_fromBlocks_zero₂₁,A.property,one_mul]

def join (z : Space) : (Fin 2 ⊕ Fin 2) → ℝ := Sum.elim z.fst.ofLp z.snd.ofLp

theorem matrix_action (z : Space) :
    ((Int.castRingHom ℝ).mapMatrix (matrix A)) *ᵥ join z =
      join (lift (linear A) z) := by
  rw [matrix,RingHom.mapMatrix_apply,Matrix.fromBlocks_map,join,fromBlocks_mulVec]
  simp only [← RingHom.mapMatrix_apply,map_one,map_zero,one_mulVec,zero_mulVec,zero_add]
  rfl

def integral (x : Plane) : Prop := ∀ i, ∃ k : ℤ, (k:ℝ) = x i
def grid (z : Space) : Prop := integral z.fst ∧ integral z.snd

theorem integral.add {x y : Plane} (hx : integral x) (hy : integral y) : integral (x+y) := by
  intro i
  obtain ⟨a,ha⟩ := hx i
  obtain ⟨b,hb⟩ := hy i
  exact ⟨a+b,by rw [Int.cast_add,ha,hb]; rfl⟩

theorem integral.sub {x y : Plane} (hx : integral x) (hy : integral y) : integral (x-y) := by
  intro i
  obtain ⟨a,ha⟩ := hx i
  obtain ⟨b,hb⟩ := hy i
  exact ⟨a-b,by rw [Int.cast_sub,ha,hb]; rfl⟩

theorem linear_integral {x : Plane} (hx : integral x) : integral (linear A x) := by
  intro i
  obtain ⟨a,ha⟩ := hx 0
  obtain ⟨b,hb⟩ := hx 1
  exact ⟨A.val i 0*a + A.val i 1*b,by rw [Int.cast_add,Int.cast_mul,Int.cast_mul,ha,hb,linear_apply]⟩

theorem lift_grid {z : Space} (h : grid z) : grid (lift (linear A) z) :=
  ⟨(linear_integral A h.1).add h.2,linear_integral A h.2⟩

theorem inverse_grid {z : Space} (h : grid z) : grid ((lift (linear A)).symm z) :=
  ⟨linear_integral A⁻¹ (h.1.sub (linear_integral A⁻¹ h.2)),linear_integral A⁻¹ h.2⟩

theorem grid_iff (z : Space) : grid (lift (linear A) z) ↔ grid z :=
  ⟨fun h => by simpa using inverse_grid A h,lift_grid A⟩

end OneSided.Jordan
