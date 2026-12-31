module

public import OneSided.BundleHolderAdapted
public import OneSided.LocalAddition
public import OneSided.MalcevRep

/-!
# Elimination of the local-coordinate hypothesis

For a C² diffeomorphism of a connected compact smooth manifold without
boundary, with a C¹ Riemannian metric and a hyperbolic splitting, both
the Hölder frames and the required family of nonlinear charts exist.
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
    [IsRiemannianManifold I M] [CompactSpace M] [ConnectedSpace M]
    [IsContMDiffRiemannianBundle I 1 W (fun x : M => TangentSpace I x)]
    {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (A : AnosovSplitting I f S U)
    (hf : ContMDiff I I 2 f) (hi : ContMDiff I I 2 f.symm)

include A hf hi

theorem localCharts : HasLocalCharts I f S U := by
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  obtain ⟨frames,adapt⟩ := A.holder_and_adapted hf hi p
  exact localCharts_of_frames hf frames adapt

variable [Nontrivial M]
    (rate : stableSpace.Equation11 (hf.mdifferentiable (by norm_num))
      (hi.mdifferentiable (by norm_num)))

include rate

theorem smooth_classification_criterion (x : M) :
    Mixing f ∧ (∃ d : ℕ, ∀ y, PolynomialGrowth (FundamentalGroup M y) d) ∧
    ((∃ (Δ : Type) (_ : Group Δ) (r : ℝ), 0 < r ∧ r < 1 ∧
        Nonempty (TorusClassification f (Module.finrank ℝ W) Δ r)) ↔
      ∃ B : Subgroup (FundamentalGroup M x), B.FiniteIndex ∧ IsMulCommutative B) :=
  A.classification_criterion hf hi (A.localCharts hf hi) rate x

theorem smooth_paper_classification
    (growth : GrowthTheorem) :
    Mixing f ∧ ∃ (Δ : Type) (_ : Group Δ) (r : ℝ), 0 < r ∧ r < 1 ∧
      Nonempty (TorusClassification f (Module.finrank ℝ W) Δ r) :=
  A.paper_classification hf hi (A.localCharts hf hi) rate growth discreteRepresentation

end OneSided.AnosovSplitting

