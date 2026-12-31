module

public import OneSided.LocalAdditionRegularRow
public import OneSided.PaperClassification

/-!
# The geometric coordinate input from local adapted frames

A finite partition of unity produces one logarithmic displacement
near the diagonal with unit derivative in the second argument.
Parametric local inversion then gives a compact family of centered
charts with the prescribed tangent frames. A C² representative in
the two frames and the spatial variable gives the row estimate with
exponent one. No exponential map or smoothness of the splitting is
needed in this construction.
-/

@[expose] public section
open Manifold Bundle
open scoped ContDiff
namespace OneSided.AnosovSplitting

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H} [I.Boundaryless]
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ W] [CompactSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}

theorem localCharts_of_frames (hf : ContMDiff I I 2 f)
    (frames : HolderFrames S U E V) (adapt : LocalAdaptedFrames S U E V) :
    HasLocalCharts I f S U := by
  obtain ⟨L,hL⟩ := LocalAddition.exists_log (M := M) (I := I)
  obtain ⟨T,_,_,A,h,ha⟩ := LocalAddition.exists_family hL adapt
  exact ⟨T,E,V,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,h.centered,L,h.smooth,h.joint,h.common,
    h.adapted ha,frames,hL.smoothLog,h.regularRow hf⟩

end OneSided.AnosovSplitting
