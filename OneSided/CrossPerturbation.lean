module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Cross maps on closed coordinate disks

Consider a product map with a contracting first block and an expanding
second block, perturbed on a closed product of disks. The perturbation
may have a constant term, for instance when the next chart is centered
near the image of the current center. We solve for the horizontal output
and vertical input simultaneously, keeping the entire fixed point
construction in the disks. No extension of the perturbation is needed.
-/

@[expose] public section

open Metric
open scoped NNReal

namespace OneSided

/-- Fixed points of a jointly contracting family depend contractively
on the parameter, with the same constant in the maximum metric. -/
private theorem cross_fixed {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {q : ℝ≥0} (hq : q < 1) (T : X → X → X)
    (hT : ∀ d e v w, dist (T d v) (T e w) ≤ q * max (dist d e) (dist v w)) :
    ∃ F : X → X, LipschitzWith q F ∧ ∀ d v, T d v = v ↔ F d = v := by
  have h (d : X) : ContractingWith q (T d) := by
    refine ⟨hq, LipschitzWith.of_dist_le_mul fun v w => ?_⟩
    simpa only [dist_self, max_eq_right dist_nonneg] using hT d d v w
  let F (d : X) := (h d).fixedPoint (T d)
  have hf (d : X) : T d (F d) = F d := (h d).fixedPoint_isFixedPt
  refine ⟨F, LipschitzWith.of_dist_le_mul ?_, fun d v => ⟨fun hv =>
    ((h d).fixedPoint_unique hv).symm, fun he => he ▸ hf d⟩⟩
  intro d e
  have b := hT d e (F d) (F e)
  rw [hf, hf] at b
  rcases le_total (dist (F d) (F e)) (dist d e) with hde | hde
  · rwa [max_eq_left hde] at b
  rw [max_eq_right hde] at b
  rcases (dist_nonneg (x := F d) (y := F e)).eq_or_lt with he | hp
  · rw [← he]
    exact mul_nonneg q.coe_nonneg dist_nonneg
  exact ((mul_lt_of_lt_one_left hp (NNReal.coe_lt_one.mpr hq)).not_ge b).elim

/-- Closed coordinate disks with the maximum product metric. -/
abbrev ClosedBox (S U : Type*) [NormedAddCommGroup S] [NormedAddCommGroup U] (R : ℝ) :=
  closedBall (0 : S) R × closedBall (0 : U) R

/-- The common origin of the two disks. -/
def boxOrigin (S U : Type*) [NormedAddCommGroup S] [NormedAddCommGroup U]
    {R : ℝ} (hR : 0 < R) : ClosedBox S U R :=
  (⟨0, mem_closedBall_self hR.le⟩, ⟨0, mem_closedBall_self hR.le⟩)

variable {S U : Type*} [NormedAddCommGroup S] [NormedAddCommGroup U]
  [CompleteSpace S] [CompleteSpace U] {R : ℝ} {a b : ℝ≥0}

/-- A small, possibly off-center perturbation of a hyperbolic product
admits a cross map on the very same box. Only the inverse of the second
block has to be Lipschitz. -/
theorem cross_perturbation (hR : 0 < R) {A : S → S} {L : U ≃ U}
    {p : ClosedBox S U R → S × U}
    (hA : LipschitzWith a A) (hL : LipschitzWith a L.symm) (hp : LipschitzWith b p)
    (hA₀ : A 0 = 0) (hL₀ : L 0 = 0) (hq : a + b < 1)
    (h₀ : ‖p (boxOrigin S U hR)‖ ≤ (1 - ((a+b : ℝ≥0) : ℝ)) * R) :
    ∃ F : ClosedBox S U R → ClosedBox S U R, LipschitzWith (a+b) F ∧
      ∀ z w : ClosedBox S U R,
        (A z.1.val + (p z).1, L z.2.val + (p z).2) = (w.1.val, w.2.val) ↔
          F (z.1, w.2) = (w.1, z.2) := by
  let o := boxOrigin S U hR
  let G (d v : ClosedBox S U R) : S × U :=
    (A d.1.val + (p (d.1,v.2)).1, L.symm (d.2.val - (p (d.1,v.2)).2))
  have ha : (a : ℝ) ≤ 1 := (NNReal.coe_lt_one.mpr (le_self_add.trans_lt hq)).le
  have hb (d e v w : ClosedBox S U R) :
      dist (G d v) (G e w) ≤ ((a+b : ℝ≥0) : ℝ) * max (dist d e) (dist v w) := by
    let D := max (dist d e) (dist v w)
    have hd : dist d e ≤ D := le_max_left _ _
    have hv : dist v w ≤ D := le_max_right _ _
    have hs : dist d.1.val e.1.val ≤ D := (max_le_iff.mp hd).1
    have hu : dist d.2.val e.2.val ≤ D := (max_le_iff.mp hd).2
    have h : dist (p (d.1,v.2)) (p (e.1,w.2)) ≤ b * D :=
      (hp.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
        (max_le hs (max_le_iff.mp hv).2) b.coe_nonneg)
    rw [Prod.dist_eq, NNReal.coe_add, add_mul]
    refine max_le (dist_add_add_le_of_le
      ((hA.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left hs a.coe_nonneg))
      (max_le_iff.mp h).1) ?_
    apply (hL.dist_le_mul _ _).trans
    apply (mul_le_mul_of_nonneg_left (dist_sub_sub_le_of_le hu (max_le_iff.mp h).2)
      a.coe_nonneg).trans
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_of_le_one_left
      (mul_nonneg b.coe_nonneg (dist_nonneg.trans hd)) ha)
  have hcenter : dist (G o o) 0 ≤ (1 - ((a+b : ℝ≥0) : ℝ)) * R := by
    change dist (A 0 + (p o).1, L.symm (0 - (p o).2)) (0,0) ≤ _
    rw [Prod.dist_eq, hA₀, zero_add]
    apply max_le
    · rw [dist_zero_right]
      exact (norm_prod_le_iff.mp h₀).1
    have hL' : L.symm 0 = 0 := L.symm_apply_eq.mpr hL₀.symm
    have h := hL.dist_le_mul (0 - (p o).2) 0
    rw [hL', zero_sub, dist_zero_right (-(p o).2), norm_neg] at h
    rw [zero_sub]
    exact h.trans ((mul_le_of_le_one_left (norm_nonneg _) ha).trans (norm_prod_le_iff.mp h₀).2)
  have radius (d : ClosedBox S U R) : dist d o ≤ R :=
    max_le (mem_closedBall.mp d.1.property) (mem_closedBall.mp d.2.property)
  have into (d v : ClosedBox S U R) : dist (G d v) 0 ≤ R := by
    apply (dist_triangle _ (G o o) _).trans
    apply (add_le_add ((hb d o v o).trans (mul_le_mul_of_nonneg_left
      (max_le (radius d) (radius v)) (a+b).coe_nonneg)) hcenter).trans
    rw [sub_mul, one_mul, add_sub_cancel]
  let T (d v : ClosedBox S U R) : ClosedBox S U R :=
    (⟨(G d v).1, (max_le_iff.mp (into d v)).1⟩, ⟨(G d v).2, (max_le_iff.mp (into d v)).2⟩)
  let : Nonempty (ClosedBox S U R) := ⟨o⟩
  let : CompleteSpace (closedBall (0 : S) R) :=
    completeSpace_coe_iff_isComplete.mpr isClosed_closedBall.isComplete
  let : CompleteSpace (closedBall (0 : U) R) :=
    completeSpace_coe_iff_isComplete.mpr isClosed_closedBall.isComplete
  obtain ⟨F,hF,he⟩ := cross_fixed hq T hb
  refine ⟨F,hF,fun z w => ?_⟩
  rw [← he, Prod.ext_iff, Prod.ext_iff, Subtype.ext_iff, Subtype.ext_iff]
  apply and_congr_right
  intro _
  change L z.2.val + (p z).2 = w.2.val ↔ L.symm (w.2.val - (p z).2) = z.2.val
  rw [L.symm_apply_eq, sub_eq_iff_eq_add, eq_comm]

/-- Verify the transition relation in moving coordinates. -/
theorem cross_step_of_perturbation (P : ClosedBox S U R → ClosedBox S U R → Prop)
    (hR : 0 < R) {A : S → S} {L : U ≃ U} {p : ClosedBox S U R → S × U}
    (hA : LipschitzWith a A) (hL : LipschitzWith a L.symm) (hp : LipschitzWith b p)
    (hA₀ : A 0 = 0) (hL₀ : L 0 = 0) (hq : a + b < 1)
    (h₀ : ‖p (boxOrigin S U hR)‖ ≤ (1 - ((a+b : ℝ≥0) : ℝ)) * R)
    (hP : ∀ z w, P z w ↔
      (A z.1.val + (p z).1, L z.2.val + (p z).2) = (w.1.val, w.2.val)) :
    ∃ F : ClosedBox S U R → ClosedBox S U R, LipschitzWith (a+b) F ∧
      ∀ z w, P z w ↔ F (z.1, w.2) = (w.1, z.2) := by
  obtain ⟨F,hF,he⟩ := cross_perturbation hR hA hL hp hA₀ hL₀ hq h₀
  exact ⟨F,hF,fun z w => (hP z w).trans (he z w)⟩

variable [NormedSpace ℝ S] [NormedSpace ℝ U]

/-- The mean value inequality supplies the Lipschitz error directly from
the derivative of the local transition. The two centers need not be
related by an exact step. Only derivatives within the closed ball enter. -/
theorem cross_step_of_derivative (P : ClosedBox S U R → ClosedBox S U R → Prop)
    (hR : 0 < R) {A : S →L[ℝ] S} {L : U ≃L[ℝ] U}
    {ψ : S × U → S × U} {D : S × U → S × U →L[ℝ] S × U}
    (hA : ‖A‖ ≤ a) (hL : ‖L.symm.toContinuousLinearMap‖ ≤ a) (hq : a+b < 1)
    (h₀ : ‖ψ 0‖ ≤ (1 - ((a+b : ℝ≥0) : ℝ)) * R)
    (hd : ∀ z ∈ closedBall (0 : S × U) R, HasFDerivWithinAt ψ (D z) (closedBall 0 R) z)
    (hb : ∀ z ∈ closedBall (0 : S × U) R, ‖D z - A.prodMap L.toContinuousLinearMap‖ ≤ b)
    (hP : ∀ z w, P z w ↔ ψ (z.1.val, z.2.val) = (w.1.val, w.2.val)) :
    ∃ F : ClosedBox S U R → ClosedBox S U R, LipschitzWith (a+b) F ∧
      ∀ z w, P z w ↔ F (z.1, w.2) = (w.1, z.2) := by
  let B := A.prodMap L.toContinuousLinearMap
  let ι (z : ClosedBox S U R) := (z.1.val, z.2.val)
  have mem (z : ClosedBox S U R) : ι z ∈ closedBall (0 : S × U) R :=
    mem_closedBall.mpr (max_le (mem_closedBall.mp z.1.property) (mem_closedBall.mp z.2.property))
  have herr : LipschitzOnWith b (ψ - ⇑B) (closedBall 0 R) :=
    (convex_closedBall (0 : S × U) R).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun z hz => (hd z hz).sub B.hasFDerivWithinAt)
      (fun z hz => NNReal.coe_le_coe.mp (hb z hz))
  let p (z : ClosedBox S U R) := ψ (ι z) - B (ι z)
  have hp : LipschitzWith b p :=
    LipschitzWith.of_dist_le_mul fun z w => herr.dist_le_mul _ (mem z) _ (mem w)
  refine cross_step_of_perturbation P hR (A := ⇑A) (L := L.toLinearEquiv.toEquiv)
    (A.lipschitzWith.weaken (NNReal.coe_le_coe.mp hA))
    (L.symm.toContinuousLinearMap.lipschitzWith.weaken (NNReal.coe_le_coe.mp hL))
    hp (map_zero A) (map_zero L) hq ?_ ?_
  · change ‖ψ 0 - B 0‖ ≤ _
    rwa [map_zero, sub_zero]
  intro z w
  rw [hP]
  change ψ (ι z) = ι w ↔ B (ι z) + (ψ (ι z) - B (ι z)) = ι w
  rw [add_sub_cancel]

end OneSided
