module

public import OneSided.VectorModelInfinitesimal

/-!
# Jacobi identity by differentiation of conjugation equivariance

An inner automorphism intertwines the conjugation orbits. Its linear
representative therefore preserves the infinitesimal bracket. Differentiating
this fact again gives the Leibniz form of the Jacobi identity.
-/

@[expose] public section
noncomputable section
namespace OneSided.LogCoordinates.GroupChart
open Function Filter Module

variable {G W : Type*} [Group G] [TopologicalSpace G] [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] (P : GroupChart W G)

theorem conjugate_bracket (g : G) (x y : W) : P.conjugate g (P.bracket x y) =
    P.bracket (P.conjugate g x) (P.conjugate g y) := by
  have hl := (P.conjugate g).hasFDerivAt.comp_hasDerivAt 0 (P.bracket_deriv x y)
  apply hl.unique
  apply (P.bracket_deriv (P.conjugate g x) (P.conjugate g y)).congr_of_eventuallyEq
  exact Eventually.of_forall fun t => by
    apply P.Exp.injective
    simp only [Function.comp_apply, ← map_smul (P.conjugate g), P.exp_conjugate, mul_inv_rev,
      inv_inv, mul_assoc, inv_mul_cancel_left]

theorem jacobi (x y z : W) :
    P.bracket x (P.bracket y z) = P.bracket (P.bracket x y) z + P.bracket y (P.bracket x z) := by
  have hl := P.bracket_deriv x (P.bracket y z)
  have hxy := P.bracket.hasFDerivAt.comp_hasDerivAt 0 (P.bracket_deriv x y)
  have hr := hxy.clm_apply (P.bracket_deriv x z)
  simp only [Function.comp_apply, zero_smul, P.zero, P.conjugate_one] at hr
  apply hl.unique
  apply hr.congr_of_eventuallyEq
  exact Eventually.of_forall fun _ => P.conjugate_bracket _ _ _

/-- The canonical Lie ring attached to a C¹ exponential chart. -/
@[instance_reducible] def lieRing : LieRing W where
  bracket x y := P.bracket x y
  add_lie x y z := by
    change P.bracket (x + y) z = P.bracket x z + P.bracket y z
    rw [map_add, add_apply]
  lie_add x y z := map_add (P.bracket x) y z
  lie_self := P.bracket_self
  leibniz_lie := P.jacobi

/-- The scalar law of the canonical Lie algebra is the original one. -/
@[instance_reducible] def lieAlgebra : letI := P.lieRing; LieAlgebra ℝ W :=
  letI := P.lieRing
  { toModule := inferInstanceAs (Module ℝ W)
    lie_smul := fun c x y => map_smul (P.bracket x) c y }

/-- No separately supplied mixed derivative: this is the chart for
the infinitesimal Lie algebra just constructed. -/
def toExponential :
    letI := P.lieRing
    letI := P.lieAlgebra
    ExponentialChart G W := by
  letI := P.lieRing
  letI := P.lieAlgebra
  refine ⟨P.Exp.symm, P.line, ?_, ?_⟩
  · let e := (finBasis ℝ W).equivFunL
    exact e.toContinuousLinearMap.contDiff.comp (P.smooth.comp
      ((e.symm.toContinuousLinearMap.contDiff.comp contDiff_fst).prodMk
        (e.symm.toContinuousLinearMap.contDiff.comp contDiff_snd)))
  · intro x y p
    have he (s : ℝ) : deriv
        (fun t => p (logConjugation P.Exp.symm x (P.Exp (s • y)) t)) 0 =
        s • p (P.bracket x y) := by
      rw [← map_smul p, ← map_smul (P.bracket x)]
      exact (p.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
        (P.bracket_deriv x (s • y))).deriv
    change HasDerivAt (fun s : ℝ => deriv
      (fun t => p (logConjugation P.Exp.symm x (P.Exp (s • y)) t)) 0)
      (p (P.bracket x y)) 0
    simp only [he]
    exact deriv_line _

end OneSided.LogCoordinates.GroupChart
