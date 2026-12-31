module

public import OneSided.JordanBlocks
import Mathlib.Tactic.LinearCombination

/-!
# Exact Euclidean norm of a planar shear

Completing a square determines the largest singular value without
choosing a singular-value decomposition. An explicit maximizing vector
then gives an exact distortion formula for every finite segment.
-/

@[expose] public section
noncomputable section
namespace OneSided.Jordan

def stretch (t : ℝ) : ℝ := (|t| + Real.sqrt (t^2 + 4)) / 2

theorem stretch_pos (t : ℝ) : 0 < stretch t := by
  unfold stretch
  positivity

theorem stretch_sq (t : ℝ) : stretch t ^ 2 = 1 + |t| * stretch t := by
  have h := Real.sq_sqrt (show 0 ≤ t^2 + 4 by positivity)
  unfold stretch
  nlinarith [sq_abs t]

@[simp] theorem stretch_neg (t : ℝ) : stretch (-t) = stretch t := by
  rw [stretch,stretch,abs_neg,neg_sq]

private theorem square_bound (d t x y : ℝ) (hd : 0 < d) (ht : 0 ≤ t)
    (he : d^2 = 1 + t*d) : (x+t*y)^2 + y^2 ≤ d^2 * (x^2+y^2) := by
  have h : d * (d^2*(x^2+y^2) - ((x+t*y)^2+y^2)) = t * (d*x-y)^2 := by
    linear_combination (d*x^2+(d+t)*y^2)*he
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ hd
  rw [h]
  positivity

theorem shear_bound (t : ℝ) (x : Plane) :
    ‖vec (x 0 + t*x 1) (x 1)‖ ≤ stretch t * ‖x‖ := by
  have hp := stretch_pos t
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,norm_sq,norm_sq,vec_zero,vec_one]
  have hb := square_bound _ _ |x 0| |x 1| hp (abs_nonneg t) (stretch_sq t)
  rw [sq_abs,sq_abs] at hb
  refine le_trans ?_ hb
  apply add_le_add_left
  rw [← sq_abs]
  gcongr
  simpa only [abs_mul] using abs_add_le (x 0) (t * x 1)

theorem shear_attained (t : ℝ) :
    ∃ x : Plane, 0 < ‖x‖ ∧ ‖vec (x 0 + t*x 1) (x 1)‖ = stretch t * ‖x‖ := by
  obtain ⟨s,hs,he⟩ : ∃ s : ℝ, s^2 = 1 ∧ t = s * |t| := by
    rcases le_total 0 t with h|h
    · exact ⟨1,one_pow _,by rw [one_mul,abs_of_nonneg h]⟩
    · exact ⟨-1,by norm_num,by rw [abs_of_nonpos h]; ring⟩
  have hp := stretch_pos t
  refine ⟨vec s (stretch t),norm_pos_iff.mpr ?_,?_⟩
  · intro hz
    exact hp.ne' (congrArg (fun v : Plane => v 1) hz)
  · have eq : s+t*stretch t = s*stretch t^2 := by
      rw [stretch_sq]
      linear_combination stretch t * he
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity),mul_pow,norm_sq,norm_sq,
      vec_zero,vec_one,vec_zero,vec_one,eq,mul_pow,hs]
    ring


theorem block_norm {a : ℝ} (ha : 0 < a) (t : ℝ) :
    ‖(block ha t).toContinuousLinearMap‖ = a * stretch t := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (mul_pos ha (stretch_pos t)).le
    intro x
    change ‖block ha t x‖ ≤ _
    rw [block_apply,norm_smul,Real.norm_eq_abs,abs_of_pos ha,mul_assoc]
    exact mul_le_mul_of_nonneg_left (shear_bound t x) ha.le
  · obtain ⟨x,hx,he⟩ := shear_attained t
    apply (mul_le_mul_iff_left₀ hx).mp
    have hb := (block ha t).toContinuousLinearMap.le_opNorm x
    change ‖block ha t x‖ ≤ _ at hb
    rw [block_apply,norm_smul,Real.norm_eq_abs,abs_of_pos ha,he,← mul_assoc] at hb
    exact hb

theorem distortion_exact {a : ℝ} (ha : 0 < a) (t : ℝ) :
    distortion (block ha t) = stretch t ^ 2 := by
  rw [distortion,block_inv,block_norm,block_norm,stretch_neg,mul_mul_mul_comm,
    mul_inv_cancel₀ ha.ne',one_mul,sq]

theorem power_exact {r : ℝ} (hr : 0 < r) (n : ℕ) :
    distortion (power hr n) = stretch ((n:ℝ)/r)^2 :=
  distortion_exact (pow_pos hr n) _

end OneSided.Jordan
