module

public import OneSided.BundleHolderStep

/-!
# Comparing complementary projections in fixed coordinates

The commutator with transport is the difference between two off-diagonal
blocks. Only the source projections need additional norm estimates.
-/

@[expose] public section
noncomputable section
namespace OneSided.BundleHolder

variable {X Y W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {S U : Submodule ℝ X} {S' U' : Submodule ℝ Y}

theorem proj_commutator (h : IsCompl S U) (h' : IsCompl S' U') (J : X →L[ℝ] Y)
    {A B C : ℝ} (hp : ∀ v, ‖proj h.symm v‖ ≤ A * ‖v‖)
    (hs : cross S h' J ≤ B) (hu : cross U h'.symm J ≤ C) (v : X) :
    ‖proj h' (J v) - J (proj h v)‖ ≤ (C*A + B*(1+A))*‖v‖ := by
  have h₁ := (cross_nonneg S h' J).trans hs
  have h₂ := (cross_nonneg U h'.symm J).trans hu
  have hp' : ‖proj h v‖ ≤ (1+A)*‖v‖ := by
    rw [proj_sub h,add_mul,one_mul]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (hp _))
  rw [proj_defect h h',add_mul,mul_assoc,mul_assoc]
  apply (norm_sub_le _ _).trans
  exact add_le_add
    ((cross_apply h'.symm J (proj_mem h.symm _)).trans (mul_le_mul hu (hp v) (norm_nonneg _) h₂))
    ((cross_apply h' J (proj_mem h _)).trans (mul_le_mul hs hp' (norm_nonneg _) h₁))

def coord (h : IsCompl S U) (r : X →L[ℝ] W) (w : W →L[ℝ] X) : W →L[ℝ] W :=
  r.comp ((proj h).comp w)

theorem coord_bound (h : IsCompl S U) (h' : IsCompl S' U')
    (r : X →L[ℝ] W) (w : W →L[ℝ] X) (r' : Y →L[ℝ] W) (w' : W →L[ℝ] Y)
    (hi : ∀ v, r (w v) = v) (hi' : ∀ v, r' (w' v) = v)
    {A B C D E d : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hd : 0 ≤ d)
    (hp : ∀ v, ‖proj h.symm v‖ ≤ A * ‖v‖)
    (hs : cross S h' (w'.comp r) ≤ B*d)
    (hu : cross U h'.symm (w'.comp r) ≤ C*d)
    (hr' : ‖r'‖ ≤ D) (hw : ‖w‖ ≤ E) :
    ‖coord h' r' w' - coord h r w‖ ≤ D*(C*A+B*(1+A))*E*d := by
  have hD := (norm_nonneg _).trans hr'
  have hE := (norm_nonneg _).trans hw
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have he : (coord h' r' w' - coord h r w) v =
      r' (proj h' ((w'.comp r) (w v)) - (w'.comp r) (proj h (w v))) := by
    simp only [coord,sub_apply,ContinuousLinearMap.comp_apply,map_sub,hi,hi']
  rw [he]
  have ht : 0 ≤ C*d*A+B*d*(1+A) := by positivity
  calc
    _ ≤ D * ‖proj h' ((w'.comp r) (w v)) - (w'.comp r) (proj h (w v))‖ :=
      (r'.le_opNorm _).trans (by gcongr)
    _ ≤ D * ((C*d*A+B*d*(1+A))*‖w v‖) :=
      mul_le_mul_of_nonneg_left (proj_commutator h h' _ hp hs hu _) hD
    _ ≤ D * ((C*d*A+B*d*(1+A))*(E*‖v‖)) := by
      gcongr
      exact (w.le_opNorm _).trans (by gcongr)
    _ = _ := by ring

end OneSided.BundleHolder

