module

public import OneSided.TorusNormalizer
import Mathlib.Topology.Covering.AddCircle
import Mathlib.GroupTheory.OrderOfElement

/-!
# Integral linear parts of the finite affine action

Taking differences removes translations. Equality on the torus then
lifts to equality of the linear maps by uniqueness of based lifts.
-/

@[expose] public section
open Function Matrix
namespace OneSided.TorusClassification

variable {n : ℕ} {M Δ : Type*} [TopologicalSpace M] [Group Δ] {r : ℝ}
    {f : M → M} (C : TorusClassification f n Δ r)

private theorem based_unique {u v : RealCoords n → RealCoords n}
    (hu : Continuous u) (hv : Continuous v) (h0 : u 0 = v 0)
    (h : ∀ t, modOne (u t) = modOne (v t)) : ∀ t, u t = v t := by
  intro t
  funext i
  exact congrFun ((AddCircle.isCoveringMap_coe (1 : ℝ)).eq_of_comp_eq
    ((continuous_apply i).comp hu) ((continuous_apply i).comp hv)
      (funext fun x ↦ congrFun (h x) i) 0 (congrFun h0 i)) t

private theorem affine_part (g : Δ) :
    ∃ (L : RealCoords n ≃L[ℝ] RealCoords n) (v : RealCoords n),
      (∀ x, IntegerPoint (L x) ↔ IntegerPoint x) ∧
      (∀ x, C.action g (modOne x) = modOne (L x + v)) := by
  obtain ⟨a,ha⟩ := C.affine g
  let L : RealCoords n ≃L[ℝ] RealCoords n := a.linear.toContinuousLinearEquiv
  have he (x : RealCoords n) : C.action g (modOne x) = modOne (L x + a 0) := by
    rw [ha]
    apply congrArg modOne
    simpa only [vadd_eq_add, add_zero] using! a.map_vadd 0 x
  refine ⟨L,a 0,fun x ↦ ?_,he⟩
  have h := (C.action g).injective.eq_iff (a := modOne x) (b := modOne 0)
  rw [he, he, modOne_eq, modOne_eq, map_zero L, zero_add, add_sub_cancel_right, sub_zero] at h
  exact h

private theorem action_add (g : Δ) {L : RealCoords n ≃L[ℝ] RealCoords n}
    {v : RealCoords n} (he : ∀ x, C.action g (modOne x) = modOne (L x + v))
    (x : RealCoords n) (t : StandardTorus n) :
    C.action g (modOne x + t) = modOne (L x) + C.action g t := by
  obtain ⟨y,rfl⟩ := modOne_quotient.surjective t
  rw [← modOne_add, he, he, map_add, add_assoc, modOne_add]

private theorem action_power (g : Δ) {L : RealCoords n ≃L[ℝ] RealCoords n}
    {v : RealCoords n} (he : ∀ x, C.action g (modOne x) = modOne (L x + v))
    (k : ℕ) (x : RealCoords n) :
    C.action (g ^ k) (modOne x) = modOne (L^[k] x) + C.action (g ^ k) 0 := by
  induction k with
  | zero =>
    rw [pow_zero, map_one]
    exact (add_zero _).symm
  | succ k ih =>
    rw [pow_succ', map_mul, iterate_succ_apply']
    change C.action g (C.action (g ^ k) (modOne x)) =
      modOne (L (L^[k] x)) + C.action g (C.action (g ^ k) 0)
    rw [ih, C.action_add g he]

theorem lift_iterate (m : ℕ) (x : RealCoords n) :
    C.toral^[m] (modOne x) = modOne (C.lift^[m] x) :=
  ((show Semiconj modOne C.lift C.toral from fun y ↦ (C.linear_lift y).symm).iterate_right m x).symm

private theorem linear_commutes (g : Δ) {L : RealCoords n ≃L[ℝ] RealCoords n}
    {v : RealCoords n} (he : ∀ x, C.action g (modOne x) = modOne (L x + v))
    {m : ℕ} (hm : ∀ t, C.toral^[m] (C.action g t) = C.action g (C.toral^[m] t)) :
    ∀ x, L (C.lift^[m] x) = C.lift^[m] (L x) := by
  have h0 : C.lift^[m] 0 = 0 := (show IsFixedPt C.lift 0 from map_zero _).iterate m
  refine based_unique (L.continuous.comp (C.lift.continuous.iterate m))
    ((C.lift.continuous.iterate m).comp L.continuous) (by rw [h0, map_zero, h0]) ?_
  intro x
  have hs := hm (modOne x)
  rw [he, C.lift_iterate, C.lift_iterate, he] at hs
  have hv := hm (modOne 0)
  rw [he, map_zero, zero_add, C.lift_iterate, C.lift_iterate, h0, he, map_zero, zero_add] at hv
  have hadd : C.lift^[m] (L x + v) = C.lift^[m] (L x) + C.lift^[m] v := by
    clear hs hv h0 hm
    induction m with
    | zero => rfl
    | succ m ih => rw [iterate_succ_apply', ih, map_add, iterate_succ_apply', iterate_succ_apply']
  rw [hadd, modOne_add, hv, modOne_add] at hs
  exact (add_right_cancel hs).symm

theorem holonomy (g : Δ) :
    ∃ (L : RealCoords n ≃L[ℝ] RealCoords n) (v : RealCoords n) (k m : ℕ),
      0 < k ∧ 0 < m ∧ (∀ x, IntegerPoint (L x) ↔ IntegerPoint x) ∧
      (∀ x, C.action g (modOne x) = modOne (L x + v)) ∧
      (∀ x, L^[k] x = x) ∧ (∀ x, L (C.lift^[m] x) = C.lift^[m] (L x)) := by
  have := C.finite
  obtain ⟨k,hk,hg⟩ := (isOfFinOrder_of_finite g).exists_pow_eq_one
  obtain ⟨L,v,hL,he⟩ := C.affine_part g
  obtain ⟨m,hm,hc⟩ := C.commutes_power
  refine ⟨L,v,k,m,hk,hm,hL,he,?_,C.linear_commutes g he (hc g)⟩
  refine based_unique (L.continuous.iterate k) continuous_id
    ((show IsFixedPt L 0 from map_zero _).iterate k) ?_
  intro x
  have h := C.action_power g he k x
  rw [hg,map_one] at h
  exact (add_zero _).symm.trans h.symm

theorem holonomy_matrix (g : Δ) : ∃ (B : (Matrix (Fin n) (Fin n) ℤ)ˣ) (v : RealCoords n),
    ∀ x, C.action g (modOne x) = modOne (B.val.map (Int.castRingHom ℝ) *ᵥ x + v) := by
  obtain ⟨L,v,hL,he⟩ := C.affine_part g
  obtain ⟨B,hB,-⟩ := integral_lift_matrix L hL
  refine ⟨B,v,fun x ↦ ?_⟩
  rw [he,hB,LinearMap.toMatrix'_mulVec]
  rfl

end OneSided.TorusClassification
