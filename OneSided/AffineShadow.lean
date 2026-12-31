module

public import OneSided.NilCorrection

/-!
# Global shadowing on a nilpotent group, including an affine offset

Left differences evolve by the linear part of the affine lift. The
same offset cancels from the error equation for an approximate orbit.
Any compatible proper left invariant metric can be used.
-/

@[expose] public section
open Function Set Metric
namespace OneSided

theorem complete_orbit {X : Type*} [MetricSpace X] {F : X ≃ₜ X} (u : ℤ → X)
    (h : ∀ i : ℤ, F (u i) = u (i+1)) (i : ℤ) : (F^i) (u 0) = u i := by
  induction i using Int.induction_on with
  | zero => simp
  | succ n ih => rw [← Splice.step,ih,h]
  | pred n ih =>
    apply F.injective
    rw [Splice.step,h,sub_add_cancel,ih]

namespace LogCoordinates.GroupChart
variable {W G : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G] [ProperSpace G]
    (P : GroupChart W G) {A : W ≃L[ℝ] W} {L : G ≃ₜ* G}
    (hl : Semiconj P.Exp A L) {F : G ≃ₜ G} {a : G} (hf : ∀ x, F x = a * L x)

include hl hf

omit [IsTopologicalGroup G] in
theorem affine_expansive (ex : BoundedExpansive A.toHomeomorph) : BoundedExpansive F := by
  rintro x y ⟨C,hC⟩
  let u := fun i : ℤ => ((F^i) x)⁻¹ * (F^i) y
  have hu (i) : L (u i) = u (i+1) := by
    unfold u
    rw [← Splice.step,← Splice.step,hf,hf,map_mul,map_inv,mul_inv_rev,
      mul_assoc,inv_mul_cancel_left]
  let v := fun i => P.Exp.symm (u i)
  have hv (i : ℤ) : A.toHomeomorph (v i) = v (i+1) := by
    apply P.Exp.injective
    change P.Exp (A (P.Exp.symm (u i))) = P.Exp (P.Exp.symm (u (i+1)))
    rw [hl _,P.Exp.apply_symm_apply,P.Exp.apply_symm_apply,hu]
  have h0 (i : ℤ) : A.toHomeomorph ((fun _ : ℤ => (0 : W)) i) = (fun _ => (0 : W)) (i+1) :=
    map_zero A
  obtain ⟨D,hD⟩ := (Metric.isBounded_iff_subset_closedBall (0 : W)).mp
    ((isCompact_closedBall (1 : G) C).image P.Exp.symm.continuous).isBounded
  have hz : v 0 = 0 := by
    apply ex
    refine ⟨D,fun i => ?_⟩
    rw [complete_orbit v hv,complete_orbit _ h0]
    apply mem_closedBall.mp
    apply hD
    apply mem_image_of_mem P.Exp.symm
    rw [mem_closedBall,← dist_mul_left ((F^i) x),show u i = _ from rfl,
      mul_inv_cancel_left,mul_one,dist_comm]
    exact hC i
  have he := congrArg P.Exp hz
  simpa [v,u,P.zero,inv_mul_eq_one] using he

theorem affine_global_shadow [FiniteDimensional ℝ W] [Group.IsNilpotent G]
    (sh : GlobalShadow A.toHomeomorph) : GlobalShadow F := by
  intro R
  obtain ⟨B,hB,corr⟩ := P.nil_correction hl sh (isCompact_closedBall (1 : G) R)
  obtain ⟨C,hC⟩ := (isBounded_iff_subset_closedBall (1 : G)).mp hB.isBounded
  refine ⟨C,fun u hu => ?_⟩
  let e := fun i : ℤ => (u (i+1))⁻¹ * F (u i)
  have he (i) : e i ∈ closedBall (1 : G) R := by
    unfold e
    rw [mem_closedBall,← dist_mul_left (u (i+1)),mul_inv_cancel_left,mul_one]
    exact hu i
  obtain ⟨b,hb,hstep⟩ := corr e he
  let v := fun i => u i * b i
  have hv (i : ℤ) : F (v i) = v (i+1) := by
    unfold v
    rw [hstep,← mul_assoc]
    unfold e
    rw [mul_inv_cancel_left,hf,hf,map_mul,mul_assoc]
  refine ⟨v 0,fun i => ?_⟩
  rw [complete_orbit v hv]
  have hh := mem_closedBall.mp (hC (hb i))
  rwa [← dist_mul_left (u i),mul_one] at hh

end LogCoordinates.GroupChart
end OneSided
