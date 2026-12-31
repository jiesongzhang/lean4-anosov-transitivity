module

public import OneSided.VectorModelMetric
public import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Constructing the infinitesimal bracket from the group law

In exponential coordinates the conjugation action is linear by the
dyadic product formula. Differentiation in the conjugating element
gives a continuous bilinear map, without any choice of Lie algebra.
-/

@[expose] public section
noncomputable section
namespace OneSided.LogCoordinates.GroupChart
open Function Filter

variable {G W : Type*} [Group G] [TopologicalSpace G] [NormedAddCommGroup W]
    [NormedSpace ℝ W] (P : GroupChart W G)

theorem double (x : W) : P.Exp (x+x) = P.Exp x * P.Exp x := by
  simpa only [one_smul, add_smul] using P.line x 1 1

theorem id_right (x : W) : law P.Exp (x, 0) = x := by simp [law, P.zero]
theorem id_left (x : W) : law P.Exp (0, x) = x := by simp [law, P.zero]
theorem square (x : W) : law P.Exp (x, x) = x+x := by simp [law, ← P.double]

/-- Action of conjugation on logarithms. -/
def act (g : G) (v : W) := P.Exp.symm (g * P.Exp v * g⁻¹)

@[simp] theorem exp_act (g : G) (v : W) : P.Exp (P.act g v) = g * P.Exp v * g⁻¹ :=
  P.Exp.apply_symm_apply _

theorem act_exp (x y : W) :
    P.act (P.Exp x) y = law P.Exp (law P.Exp (x,y), -x) := by simp [act, law, P.neg]

theorem continuous_act (g : G) : Continuous (P.act g) := by
  obtain ⟨x, rfl⟩ := P.Exp.surjective g
  have hc := P.smooth.continuous
  simp only [show P.act (P.Exp x) =
    fun y => law P.Exp (law P.Exp (x,y), -x) from funext (P.act_exp x)]
  exact hc.comp ((hc.comp (continuous_const.prodMk continuous_id)).prodMk continuous_const)

theorem act_add (g : G) (x y : W) : P.act g (x+y) = P.act g x + P.act g y := by
  apply additive_of_product_hom (law P.Exp) (P.smooth.differentiable one_ne_zero _) P.id_right
    P.id_left P.square _ (P.continuous_act g) _ x y
  intro v w
  apply P.Exp.injective
  simp [mul_assoc]

def conjugate (g : G) : W →L[ℝ] W :=
  let A : W →+ W := AddMonoidHom.mk' (P.act g) (P.act_add g)
  A.toRealLinearMap (P.continuous_act g)

theorem conjugate_apply (g : G) (x : W) : P.conjugate g x = P.act g x := rfl

@[simp] theorem exp_conjugate (g : G) (x : W) :
    P.Exp (P.conjugate g x) = g * P.Exp x * g⁻¹ := P.exp_act g x

@[simp] theorem conjugate_one (x : W) : P.conjugate 1 x = x := by
  apply P.Exp.injective
  simp

/-- The derivative in the conjugating variable, for each fixed vector. -/
def rightDeriv (y : W) : W →L[ℝ] W :=
  fderiv ℝ (fun x => P.conjugate (P.Exp x) y) 0

theorem has_rightDeriv (y : W) :
    HasFDerivAt (fun x => P.conjugate (P.Exp x) y) (P.rightDeriv y) 0 := by
  apply DifferentiableAt.hasFDerivAt
  have hm := P.smooth.differentiable one_ne_zero
  simp only [P.conjugate_apply, P.act_exp]
  exact (hm.comp ((hm.comp (differentiable_id.prodMk (differentiable_const y))).prodMk
    differentiable_id.neg)) _

theorem rightDeriv_add (y z : W) : P.rightDeriv (y+z) = P.rightDeriv y + P.rightDeriv z := by
  apply (P.has_rightDeriv _).unique
  apply ((P.has_rightDeriv y).add (P.has_rightDeriv z)).congr_of_eventuallyEq
  exact Eventually.of_forall fun x => map_add (P.conjugate (P.Exp x)) _ _

theorem rightDeriv_smul (c : ℝ) (y : W) : P.rightDeriv (c • y) = c • P.rightDeriv y := by
  apply (P.has_rightDeriv _).unique
  apply ((P.has_rightDeriv y).const_smul c).congr_of_eventuallyEq
  exact Eventually.of_forall fun x => map_smul (P.conjugate (P.Exp x)) _ _

variable [FiniteDimensional ℝ W]

/-- The infinitesimal adjoint action, as a continuous bilinear operator. -/
def bracket : W →L[ℝ] W →L[ℝ] W :=
  let A : W →ₗ[ℝ] W →L[ℝ] W :=
    { toFun := P.rightDeriv
      map_add' := P.rightDeriv_add
      map_smul' := P.rightDeriv_smul }
  A.toContinuousLinearMap.flip

theorem bracket_deriv (x y : W) :
    HasDerivAt (fun t : ℝ => P.conjugate (P.Exp (t • x)) y) (P.bracket x y) 0 :=
  (P.has_rightDeriv y).comp_hasDerivAt_of_eq 0 (deriv_line x) (by simp)

theorem bracket_self (x : W) : P.bracket x x = 0 := by
  apply (P.bracket_deriv x x).unique
  apply (hasDerivAt_const 0 x).congr_of_eventuallyEq
  exact Eventually.of_forall fun t => by
    apply P.Exp.injective
    have he : P.Exp (t • x) * P.Exp x = P.Exp x * P.Exp (t • x) := by
      simpa only [one_smul, P.line] using congrArg (fun s : ℝ => P.Exp (s • x)) (add_comm t 1)
    rw [P.exp_conjugate, he, mul_inv_cancel_right]

end OneSided.LogCoordinates.GroupChart
