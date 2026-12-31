module

public import OneSided.BundleHolderAlphaFrames
public import OneSided.BundleHolderAlphaProjector
public import OneSided.BundleHolderAlphaAtlas

/-!
# Adapted frames for C¹ diffeomorphisms with Hölder derivative

Only the forward derivative is assumed locally Hölder. The inverse
need merely be differentiable.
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
    [IsRiemannianManifold I M] [CompactSpace M] [PreconnectedSpace M]
    [IsContMDiffRiemannianBundle I 1 W (fun x : M => TangentSpace I x)]
    {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (A : AnosovSplitting I f S U)
    (hf : COneHolder I f) (hi : MDifferentiable I I f.symm)

include A hf hi

theorem holder_and_adapted_alpha (p : M) :
    HolderFrames S U (S p) (U p) ∧ LocalAdaptedFrames S U (S p) (U p) :=
  BundleHolder.holder_and_adapted A.split
    (BundleHolder.projector_holder_alpha A hf (hf.inverse hi)) p

theorem constant_ranks_alpha (p y : M) :
    Module.finrank ℝ (S p) = Module.finrank ℝ (S y) ∧
    Module.finrank ℝ (U p) = Module.finrank ℝ (U y) := by
  obtain ⟨⟨s⟩,⟨u⟩⟩ := BundleHolder.axis_isometries A.split
    (BundleHolder.projector_holder_alpha A hf (hf.inverse hi)) p y
  exact ⟨s.toLinearEquiv.finrank_eq,u.toLinearEquiv.finrank_eq⟩

end OneSided.AnosovSplitting
