module

public import OneSided.Equation11
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-!
# The Euclidean Jordan plane in Example 1

The block J(a,t) is a positive dilation followed by the upper shear
with parameter t. Testing on the second unit vector gives a quadratic
lower bound for distortion. The triangle inequality gives a matching
upper bound. All norms here are Euclidean operator norms.
-/

@[expose] public section
noncomputable section
namespace OneSided.Jordan

abbrev Plane := EuclideanSpace ℝ (Fin 2)
def vec (x y : ℝ) : Plane := WithLp.toLp 2 ![x,y]

@[simp] theorem vec_zero (x y : ℝ) : vec x y 0 = x := rfl
@[simp] theorem vec_one (x y : ℝ) : vec x y 1 = y := rfl

theorem plane_ext {x y : Plane} (h₀ : x 0 = y 0) (h₁ : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  · exact h₀
  · exact h₁

theorem norm_sq (x : Plane) : ‖x‖^2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

@[simp] theorem norm_fst (x : ℝ) : ‖vec x 0‖ = |x| := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _),norm_sq]
  simp

@[simp] theorem norm_snd (y : ℝ) : ‖vec 0 y‖ = |y| := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _),norm_sq]
  simp

theorem snd_le (x : Plane) : |x 1| ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (norm_nonneg _),sq_abs,norm_sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

variable {a : ℝ} (ha : 0 < a) (t : ℝ)

/-- Dilation by a and upper triangular shear by t. -/
def block : Plane ≃L[ℝ] Plane :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => a • vec (x 0 + t * x 1) (x 1)
      invFun := fun x => a⁻¹ • vec (x 0 - t * x 1) (x 1)
      map_add' := by
        intro x y
        apply plane_ext <;> simp <;> ring
      map_smul' := by
        intro b x
        apply plane_ext <;> simp <;> ring
      left_inv := by
        intro x
        apply plane_ext <;> simp <;> field_simp; ring
      right_inv := by
        intro x
        apply plane_ext <;> simp <;> field_simp; ring }

theorem block_apply (x : Plane) : block ha t x = a • vec (x 0 + t*x 1) (x 1) := rfl

theorem block_inv : (block ha t).symm = block (inv_pos.mpr ha) (-t) := by
  apply ContinuousLinearEquiv.ext
  funext x
  change a⁻¹ • vec (x 0 - t*x 1) (x 1) = _
  rw [block_apply,neg_mul,sub_eq_add_neg]

theorem block_upper : ‖(block ha t).toContinuousLinearMap‖ ≤ a * (1 + |t|) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖block ha t x‖ ≤ _
  have h : vec (x 0 + t*x 1) (x 1) = x + vec (t*x 1) 0 := by
    apply plane_ext <;> simp
  rw [block_apply,h,norm_smul,Real.norm_eq_abs,abs_of_pos ha,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ha.le
  apply (norm_add_le _ _).trans
  rw [norm_fst,abs_mul,add_mul,one_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (snd_le _) (abs_nonneg _))

theorem block_lower : a * ‖vec t 1‖ ≤ ‖(block ha t).toContinuousLinearMap‖ := by
  have h := (block ha t).toContinuousLinearMap.le_opNorm (vec 0 1)
  change ‖block ha t (vec 0 1)‖ ≤ _ at h
  rw [block_apply,norm_smul,Real.norm_eq_abs,abs_of_pos ha] at h
  simpa using h

theorem distortion_block :
    1 + t^2 ≤ distortion (block ha t) ∧ distortion (block ha t) ≤ (1+|t|)^2 := by
  rw [distortion,block_inv]
  constructor
  · have he : ‖vec (-t) 1‖ = ‖vec t 1‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),norm_sq,norm_sq]
      simp
    refine le_trans ?_ (mul_le_mul (block_lower ha t) (block_lower (inv_pos.mpr ha) (-t))
      (by positivity) (norm_nonneg _))
    rw [he,mul_mul_mul_comm, mul_inv_cancel₀ ha.ne',one_mul,← sq,norm_sq]
    simp [add_comm]
  · refine (mul_le_mul (block_upper ha t) (block_upper (inv_pos.mpr ha) (-t))
      (norm_nonneg _) (by positivity)).trans ?_
    rw [abs_neg,mul_mul_mul_comm,mul_inv_cancel₀ ha.ne',one_mul,sq]

end OneSided.Jordan
