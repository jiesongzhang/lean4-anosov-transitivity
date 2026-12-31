module

public import OneSided.VectorModelLog
public import OneSided.VectorModelTrotter
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Instances.RealVectorSpace

/-!
# The real operator of a continuous group automorphism

The group need not be abelian here. The dyadic product formula proves
that the logarithmic representative is additive, hence real-linear.
We then differentiate its equivariance under conjugation to show that
it preserves the Lie bracket.
-/

@[expose] public section

noncomputable section
namespace OneSided.ExponentialChart
open LogCoordinates Filter

variable {G L : Type*} [Group G] [TopologicalSpace G] [LieRing L] [LieAlgebra ℝ L]
    [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
    [FiniteDimensional ℝ L] (D : ExponentialChart G L) (F : G ≃ₜ* G)

/-- Transport the automorphism as a homeomorphism first. -/
def onLog : L ≃ₜ L := (D.log.symm.trans F.toHomeomorph).trans D.log

@[simp] theorem onLog_log (x : G) : D.onLog F (D.log x) = D.log (F x) := by
  change D.log (F (D.log.symm (D.log x))) = _
  rw [Homeomorph.symm_apply_apply]

theorem onLog_add (X Y : L) :
    D.onLog F (X + Y) = D.onLog F X + D.onLog F Y := by
  let e := (Module.finBasis ℝ L).equivFunL
  let m := logProduct D.log e
  let u := (e.symm.toHomeomorph.trans (D.onLog F)).trans e.toHomeomorph
  have hu (z) : u z = e (D.onLog F (e.symm z)) := rfl
  have hhom (z w) : u (m (z, w)) = m (u z, u w) := by
    simp only [m, logProduct, hu, ContinuousLinearEquiv.symm_apply_apply, D.onLog_log, map_mul]
    simp [onLog]
    rfl
  have hadd := additive_of_product_hom m (D.smooth.differentiable one_ne_zero _)
    (by intro; simp [m, logProduct]) (by intro; simp [m, logProduct])
    (by intro; simp [m, logProduct, D.log_square]) u u.continuous hhom (e X) (e Y)
  apply e.injective
  rw [map_add e]
  simpa only [hu, map_add e.symm, ContinuousLinearEquiv.symm_apply_apply] using hadd

/-- The real linear representative in the Lie algebra, constructed even
before the stable eigenvalues are compared. -/
def linear : L ≃L[ℝ] L :=
  let a : L ≃+ L := { toEquiv := (D.onLog F).toEquiv, map_add' := D.onLog_add F }
  a.toRealLinearEquiv (D.onLog F).continuous (D.onLog F).symm.continuous

theorem linear_apply (X : L) : D.linear F X = D.log (F (D.log.symm X)) := rfl

@[simp] theorem linear_log (x : G) : D.linear F (D.log x) = D.log (F x) :=
  D.onLog_log F x

@[simp] theorem exp_linear (X : L) : D.log.symm (D.linear F X) = F (D.log.symm X) := by
  rw [D.linear_apply, Homeomorph.symm_apply_apply]

theorem linear_conjugation (X : L) (y : G) (t : ℝ) :
    D.linear F (logConjugation D.log X y t) =
      logConjugation D.log (D.linear F X) (F y) t := by
  rw [logConjugation, logConjugation, D.linear_log, map_mul F, map_mul F, map_inv F,
    ← D.exp_linear F (t • X), map_smul (D.linear F)]

/-- Bracket preservation follows from the infinitesimal conjugation
identity for the original group. -/
theorem linear_bracket (X Y : L) :
    D.linear F ⁅X, Y⁆ = ⁅D.linear F X, D.linear F Y⁆ := by
  apply sub_eq_zero.mp
  by_contra h
  obtain ⟨p, hp, _⟩ := Submodule.exists_le_ker_of_notMem
    (p := (⊥ : Submodule ℝ L)) (fun hv => h ((Submodule.mem_bot ℝ).mp hv))
  have h1 := D.conjugation_deriv_zero X (D.log.symm Y)
    (p.comp (D.linear F).toLinearEquiv.toLinearMap)
  have h2 := D.conjugation_deriv_zero (D.linear F X) (F (D.log.symm Y)) p
  have hEq := h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun t =>
    congrArg p (D.linear_conjugation F X (D.log.symm Y) t)))
  apply hp
  rw [map_sub, sub_eq_zero]
  rw [Homeomorph.apply_symm_apply] at hEq
  exact hEq

/-- The same map bundled as an automorphism of the real Lie algebra. -/
def lie : L ≃ₗ⁅ℝ⁆ L where
  toLinearMap := (D.linear F).toLinearEquiv.toLinearMap
  map_lie' := D.linear_bracket F _ _
  invFun := (D.linear F).symm
  left_inv := (D.linear F).symm_apply_apply
  right_inv := (D.linear F).apply_symm_apply

end OneSided.ExponentialChart
