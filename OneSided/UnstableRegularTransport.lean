module

public import OneSided.UnstableRegularCoordinateEstimate

/-!
# Transport of complementary projections through a coordinate change
-/

@[expose] public section
noncomputable section
open Function Filter Set Topology
open scoped ContDiff
namespace OneSided.UnstableRegular

open BundleHolder

variable {X Y W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {S U : Submodule ℝ X} {S' U' : Submodule ℝ Y}
    {h : IsCompl S U} {k : IsCompl S' U'} {D : X ≃L[ℝ] Y}

lemma coord_idempotent (h : IsCompl S U) (r : X →L[ℝ] W) (w : W →L[ℝ] X)
    (hr : ∀ v, w (r v) = v) : coord h r w * coord h r w = coord h r w := by
  ext v
  change r (proj h (w (r (proj h (w v))))) = r (proj h (w v))
  rw [hr,proj_self h (proj_mem h _)]

lemma coord_fixed (h : IsCompl S U) (r : X →L[ℝ] W) (w : W →L[ℝ] X)
    (hr : ∀ v, w (r v) = v) (hw : ∀ v, r (w v) = v) (v : W) :
    coord h r w v = v ↔ w v ∈ S := by
  change r (proj h (w v)) = v ↔ _
  constructor
  · intro hv
    have h₁ := congrArg w hv
    rw [hr] at h₁
    exact h₁ ▸ proj_mem h (w v)
  · intro hv
    rw [proj_self h hv, hw]

lemma coord_zero (h : IsCompl S U) (r : X →L[ℝ] W) (w : W →L[ℝ] X)
    (hr : ∀ v, w (r v) = v) (v : W) :
    coord h r w v = 0 ↔ w v ∈ U := by
  change r (proj h (w v)) = 0 ↔ _
  constructor
  · intro hv
    have h₁ := congrArg w hv
    rw [hr,map_zero] at h₁
    have h₂ := proj_add h (w v)
    rw [h₁,zero_add] at h₂
    exact h₂ ▸ proj_mem h.symm (w v)
  · intro hv
    rw [proj_zero h hv,map_zero]

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
lemma inv_coord (D : X ≃L[ℝ] Y)
    (rx : X →L[ℝ] W) (wx : W →L[ℝ] X) (ry : Y →L[ℝ] W) (wy : W →L[ℝ] Y)
    (hx : ∀ v, rx (wx v) = v) (hy : ∀ v, wy (ry v) = v) :
    rx.comp (D.symm.toContinuousLinearMap.comp wy) *
      ry.comp (D.toContinuousLinearMap.comp wx) = 1 := by
  ext v
  change rx (D.symm (wy (ry (D (wx v))))) = v
  rw [hy,D.symm_apply_apply,hx]

theorem Estimates.identities {C d R : ℝ} (H : Estimates h k D C d R)
    (rx : X →L[ℝ] W) (wx : W →L[ℝ] X) (ry : Y →L[ℝ] W) (wy : W →L[ℝ] Y)
    (hx : ∀ v, wx (rx v) = v) (hy : ∀ v, wy (ry v) = v)
    (hx' : ∀ v, rx (wx v) = v) (hy' : ∀ v, ry (wy v) = v) :
    let A := ry.comp (D.toContinuousLinearMap.comp wx)
    let B := rx.comp (D.symm.toContinuousLinearMap.comp wy)
    let P := coord h.symm rx wx
    let Q := coord k.symm ry wy
    A*B = 1 ∧ (1-Q)*A*(1-P) = (1-Q)*A ∧ P*B*Q = B*Q := by
  intro A B P Q
  have ab : A*B = 1 := inv_coord D.symm ry wy rx wx hy' hx
  have ba : B*A = 1 := inv_coord D rx wx ry wy hx' hy
  have hh : Q*Q = Q := coord_idempotent _ _ _ hy
  have hm : A*P = Q*A := by
    ext v
    change ry (D (wx (rx (proj h.symm (wx v))))) =
      ry (proj k.symm (wy (ry (D (wx v)))))
    rw [hx,hy]
    exact congrArg ry (proj_natural h.symm k.symm D.toContinuousLinearMap
      H.unstable H.stable (wx v))
  have hb : P*B = B*Q := by
    calc
      P*B = (B*A)*(P*B) := by rw [ba,one_mul]
      _ = B*Q := by rw [mul_assoc,← mul_assoc A,hm,mul_assoc Q,ab,mul_one]
  refine ⟨ab,?_,?_⟩
  · rw [mul_sub,mul_one,mul_assoc,hm,← mul_assoc,sub_mul 1 Q Q,one_mul,hh,sub_self,zero_mul,sub_zero]
  · rw [hb,mul_assoc,hh]

end OneSided.UnstableRegular
