module

public import OneSided.HolderLengthCriterion
public import OneSided.GromovGrowth
public import OneSided.SuppliedRestriction

/-!
# A lower-regularity classification with a pointwise test

The base is nontrivial. Both subbundles then have positive rank, and
there is no dimension restriction in the hypotheses. The chartwise
Hölder condition concerns the derivative of the forward map only.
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


theorem theoremA_holder [Nontrivial M]
    (rate : stableSpace.Equation11 (hf.c1.mdifferentiable one_ne_zero) hi) :
    Mixing f ∧ ∃ (Δ : Type) (_ : Group Δ) (r : ℝ), 0 < r ∧ r < 1 ∧
      Nonempty (TorusClassification f (Module.finrank ℝ W) Δ r) :=
  A.continuous_classification_alpha hf hi rate growthTheorem

theorem theoremA_holder_vectors [Nontrivial M]
    (hl : ∀ x : M, ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧
      ∀ u ∈ S x, ∀ v ∈ S x,
        ‖mfderiv I I (f^[n]) x u‖ * ‖v‖ ≤
          Real.exp (ε * n) * (‖u‖ * ‖mfderiv I I (f^[n]) x v‖)) :
    Mixing f ∧ ∃ (Δ : Type) (_ : Group Δ) (r : ℝ), 0 < r ∧ r < 1 ∧
      Nonempty (TorusClassification f (Module.finrank ℝ W) Δ r) :=
  A.theoremA_holder hf hi (A.equation11_of_vectors_holder hf hi hl)

theorem theoremA_holder_liminf [Nontrivial M]
    (hl : ∀ x : M, Filter.liminf (fun n : ℕ =>
      Real.log (FiberCocycle.condition (A.stableRestriction
        (hf.c1.mdifferentiable one_ne_zero) hi n x)) / n) Filter.atTop = 0) :
    Mixing f ∧ ∃ (Δ : Type) (_ : Group Δ) (r : ℝ), 0 < r ∧ r < 1 ∧
      Nonempty (TorusClassification f (Module.finrank ℝ W) Δ r) := by
  simp only [A.condition_eq_stableSpace] at hl
  exact A.theoremA_holder hf hi (A.equation11_of_liminf_holder hf hi hl)

theorem theoremA_holder_line (x : M) (h : Module.finrank ℝ (S x) = 1) :
    Mixing f ∧ ∃ (Δ : Type) (_ : Group Δ) (r : ℝ), 0 < r ∧ r < 1 ∧
      Nonempty (TorusClassification f (Module.finrank ℝ W) Δ r) :=
  A.classification_line_at_alpha hf hi x h growthTheorem

/-- Applied to the expanding direction, with the **forward** derivative on U.
The final lines give the forward lift, the descended map and the forward conjugacy. -/
theorem theoremA_unstable_holder [Nontrivial M]
    (hu : A.unstableEquation11 (hf.c1.mdifferentiable one_ne_zero)
      hi) :
    Mixing f ∧ ∃ (Δ : Type) (_ : Group Δ) (r : ℝ)
      (C : TorusClassification f.symm (Module.finrank ℝ W) Δ r), 0 < r ∧ r < 1 ∧
    1 < r⁻¹ ∧
    (∀ v, IntegerPoint (C.lift.symm v) ↔ IntegerPoint v) ∧
    LiftHyperbolic C.lift.symm.toLinearEquiv.toLinearMap ∧
    (∀ z, RealEigenvalue C.lift.symm.toLinearEquiv.toLinearMap z → 1 < ‖z‖ → ‖z‖ = r⁻¹) ∧
    (∀ v, C.toral.symm (modOne v) = modOne (C.lift.symm v)) ∧
    (∀ t, C.model.symm (Orbit.mk C.action t) = Orbit.mk C.action (C.toral.symm t)) ∧
    (∀ x, C.conj (f x) = C.model.symm (C.conj x)) :=
  A.unstable_classification_alpha hf hi hu growthTheorem

end OneSided.AnosovSplitting
