module

public import OneSided.HolderFrames

/-!
# Adapted frames in local tangent coordinates

A frame is continuous near its base point. Both the stable and the
unstable columns are isometric in the Riemannian metric. No choice
of one frame varying continuously on the whole manifold is needed.
-/

@[expose] public section
open Manifold Bundle Filter Topology
namespace OneSided.AnosovSplitting

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsManifold I 1 M]

def LocalAdaptedFrames (S U : ∀ x : M, Submodule ℝ (TangentSpace I x))
    (E V : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] : Prop :=
  ∀ x : M, ∃ Q : M → ((E × V) ≃L[ℝ] W), ∀ᶠ y in 𝓝 x,
    ContinuousAt (fun z => (Q z : (E × V) →L[ℝ] W)) y ∧
    (∀ z, (trivializationAt W (TangentSpace I) x).symmL ℝ y (Q y z) ∈ S y ↔ z.2 = 0) ∧
    (∀ z, (trivializationAt W (TangentSpace I) x).symmL ℝ y (Q y z) ∈ U y ↔ z.1 = 0) ∧
    (∀ u, ‖(trivializationAt W (TangentSpace I) x).symmL ℝ y (Q y (u,0))‖ = ‖u‖) ∧
    (∀ v, ‖(trivializationAt W (TangentSpace I) x).symmL ℝ y (Q y (0,v))‖ = ‖v‖)

end OneSided.AnosovSplitting
