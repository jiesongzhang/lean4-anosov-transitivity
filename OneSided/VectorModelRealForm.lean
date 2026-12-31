module

public import OneSided.VectorModelCanonical
public import OneSided.StableRoots

/-!
# Real and imaginary parts in the scalar extension

The inclusion used in the canonical model is a real form. Its inverse on
pairs is given by tensoring the two real coordinate projections.
-/

@[expose] public section
noncomputable section

namespace OneSided
open scoped TensorProduct
variable (L : Type*) [LieRing L] [LieAlgebra ℝ L]

/-- Extend a real linear functional on the scalar factor to a projection. -/
def complexLiePart (p : ℂ →ₗ[ℝ] ℝ) : (ℂ ⊗[ℝ] L) →ₗ[ℝ] L :=
  (TensorProduct.lid ℝ L).toLinearMap.comp
    (TensorProduct.map p (LinearMap.id : L →ₗ[ℝ] L))

@[simp] theorem complexLiePart_tmul (p : ℂ →ₗ[ℝ] ℝ) (z : ℂ) (x : L) :
    complexLiePart L p (z ⊗ₜ[ℝ] x) = p z • x := by simp [complexLiePart]

theorem complexLieInclusion_realForm : IsRealForm (complexLieInclusion L).toLinearMap := by
  let i := (complexLieInclusion L).toLinearMap
  let a := complexLiePart L Complex.reLm
  let b := complexLiePart L Complex.imLm
  let u (p : L × L) := i p.1 + Complex.I • i p.2
  let v (z : ℂ ⊗[ℝ] L) := (a z, b z)
  have smul_i (z : ℂ) (x : L) : z • i x = z ⊗ₜ[ℝ] x := by
    change z • ((1 : ℂ) ⊗ₜ[ℝ] x) = _
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have h (x y : L) : u (x, y) = (1 : ℂ) ⊗ₜ[ℝ] x + Complex.I ⊗ₜ[ℝ] y := by
    change i x + Complex.I • i y = _
    rw [smul_i]
    rfl
  have hl : Function.LeftInverse v u := by
    rintro ⟨x, y⟩
    simp [v, h, a, b]
  have hr : Function.RightInverse v u := by
    intro z
    refine z.inductionOn ?_ ?_
    · intro c x
      change u (a (c ⊗ₜ[ℝ] x), b (c ⊗ₜ[ℝ] x)) = _
      rw [h]
      simp only [a,b,complexLiePart_tmul,Complex.reLm_coe,Complex.imLm_coe]
      rw [TensorProduct.tmul_smul, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', TensorProduct.smul_tmul', ← TensorProduct.add_tmul]
      simp [Complex.real_smul, Complex.re_add_im]
    · intro x y hx hy
      simp only [u, v, map_add, smul_add] at hx hy ⊢
      rw [add_add_add_comm, hx, hy]
  exact ⟨hl.injective, hr.surjective⟩

end OneSided
