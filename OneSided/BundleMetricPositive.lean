module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Analysis.Convex.Basic

/-!
# The convex set of coercive symmetric forms

The quantitative lower bound gives the boundedness of the open unit
ball required in the topological construction of a Riemannian bundle.
-/

@[expose] public section
noncomputable section
open Bornology Function Set
namespace OneSided.BundleMetric

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def Positive (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Set (E →L[ℝ] E →L[ℝ] ℝ) :=
  {B | (∀ u v, B u v = B v u) ∧ ∃ c : ℝ, 0 < c ∧ ∀ v, c*‖v‖^2 ≤ B v v}

theorem positive_convex (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Convex ℝ (Positive E) := by
  rintro A ⟨hA,c,hc,ha⟩ B ⟨hB,d,hd,hb⟩ a b ha' hb' he
  have happly (u v : E) :
      (a • A + b • B) u v = a*(A u v) + b*(B u v) := rfl
  constructor
  · intro u v
    rw [happly,happly,hA,hB]
  refine ⟨a*c+b*d,?_,?_⟩
  · rcases ha'.eq_or_lt with h|h
    · rw [← h,zero_add] at he
      rw [← h,he,zero_mul,zero_add,one_mul]
      exact hd
    · exact add_pos_of_pos_of_nonneg (mul_pos h hc) (mul_nonneg hb' hd.le)
  intro v
  rw [happly,add_mul,mul_assoc,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (ha v) ha')
    (mul_le_mul_of_nonneg_left (hb v) hb')

theorem positive_pos {B : E →L[ℝ] E →L[ℝ] ℝ} (h : B ∈ Positive E)
    (v : E) (hv : v ≠ 0) : 0 < B v v := by
  obtain ⟨_,c,hc,hb⟩ := h
  exact (mul_pos hc (pow_pos (norm_pos_iff.mpr hv) 2)).trans_le (hb v)

theorem positive_bounded {B : E →L[ℝ] E →L[ℝ] ℝ} (h : B ∈ Positive E) :
    IsVonNBounded ℝ {v : E | B v v < 1} := by
  obtain ⟨_,c,hc,hb⟩ := h
  apply (NormedSpace.isVonNBounded_iff' ℝ).mpr
  refine ⟨Real.sqrt (1/c),?_⟩
  intro v hv
  exact (Real.le_sqrt_of_sq_le ((le_div_iff₀' hc).mpr ((hb v).trans (le_of_lt hv))))

def pullInner (A : E →L[ℝ] F) : E →L[ℝ] E →L[ℝ] ℝ :=
  (((innerSL ℝ (E := F)).comp A).flip.comp A).flip

theorem pullInner_apply (A : E →L[ℝ] F) (u v : E) :
    pullInner A u v = inner ℝ (A u) (A v) := rfl

theorem pullInner_positive {A : E →L[ℝ] F} {B : F →L[ℝ] E} (h : LeftInverse B A) :
    pullInner A ∈ Positive E := by
  have hB : 0 < ‖B‖+1 := by positivity
  refine ⟨fun u v => real_inner_comm _ _,1/(‖B‖+1)^2,by positivity,?_⟩
  intro v
  rw [pullInner_apply,real_inner_self_eq_norm_sq,div_mul_eq_mul_div,one_mul,
    div_le_iff₀' (by positivity),← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  calc
    _ = ‖B (A v)‖ := by rw [h v]
    _ ≤ ‖B‖ * ‖A v‖ := B.le_opNorm _
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)

end OneSided.BundleMetric

