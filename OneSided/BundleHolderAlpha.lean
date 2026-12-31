module

public import OneSided.BundleHolderAlphaDynamics
public import OneSided.BundleHolderAlphaPositive
public import OneSided.InverseTorus

/-!
# Classification for C¹ diffeomorphisms with locally Hölder derivative

The forward derivative is checked in charts chosen separately at each
point. Only differentiability of the inverse is assumed. All results
allow an arbitrary continuous tangent metric and arbitrary compatible
distance on the base. The group input is kept explicit in this module.
-/

@[expose] public section
open Manifold Bundle
open scoped ContDiff
namespace OneSided.AnosovSplitting

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [CompactSpace M] [ConnectedSpace M]
    {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (A : AnosovSplitting I f S U)
    (hf : COneHolder I f) (hi : MDifferentiable I I f.symm)

include A hf hi

theorem classification_line_at_alpha (x : M) (h : Module.finrank ℝ (S x) = 1)
    (growth : GrowthTheorem) :
    Mixing f ∧ ∃ (Δ : Type) (_ : Group Δ) (r : ℝ), 0 < r ∧ r < 1 ∧
      Nonempty (TorusClassification f (Module.finrank ℝ W) Δ r) := by
  have := A.nontrivial_of_stable x (by rw [h]; exact Nat.zero_lt_one)
  exact A.continuous_classification_alpha hf hi
    (A.equation11_of_line_at hf.c1 (hf.inverse hi).c1 x h) growth

/-- Applied to the expanding direction, with the **forward** derivative on U.
The final lines give the forward lift, the descended map and the forward conjugacy. -/
theorem unstable_classification_alpha [Nontrivial M]
    (hu : A.unstableEquation11 (hf.c1.mdifferentiable one_ne_zero)
      hi) (growth : GrowthTheorem) :
    Mixing f ∧ ∃ (Δ : Type) (_ : Group Δ) (r : ℝ)
      (C : TorusClassification f.symm (Module.finrank ℝ W) Δ r), 0 < r ∧ r < 1 ∧
    1 < r⁻¹ ∧
    (∀ v, IntegerPoint (C.lift.symm v) ↔ IntegerPoint v) ∧
    LiftHyperbolic C.lift.symm.toLinearEquiv.toLinearMap ∧
    (∀ z, RealEigenvalue C.lift.symm.toLinearEquiv.toLinearMap z → 1 < ‖z‖ → ‖z‖ = r⁻¹) ∧
    (∀ v, C.toral.symm (modOne v) = modOne (C.lift.symm v)) ∧
    (∀ t, C.model.symm (Orbit.mk C.action t) = Orbit.mk C.action (C.toral.symm t)) ∧
    (∀ x, C.conj (f x) = C.model.symm (C.conj x)) := by
  have hr := A.reverse (hf.c1.mdifferentiable one_ne_zero) hi
  have hu' := (A.unstableEquation11_iff (hf.c1.mdifferentiable one_ne_zero)
    hi hf.c1 (hf.inverse hi).c1).mp hu
  obtain ⟨hm,Δ,_,r,h0,h1,⟨C⟩⟩ := hr.continuous_classification_alpha (hf.inverse hi)
    (hf.c1.mdifferentiable one_ne_zero) hu' growth
  exact ⟨Mixing.of_inverse hm,Δ,inferInstance,r,C,h0,h1,C.forward_of_inverse h0 h1⟩

end OneSided.AnosovSplitting
