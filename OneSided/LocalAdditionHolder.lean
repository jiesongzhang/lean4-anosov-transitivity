module

public import OneSided.LocalAdditionHolderStep
public import OneSided.PaperClassification

/-!
# Centered charts from C¹ dynamics with locally Hölder derivative

At each pair of frames the estimate uses the derivative's local
exponent in the corresponding fixed manifold charts.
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

theorem localCharts_of_holder_frames (hf : COneHolder I f)
    (frames : HolderFrames S U E V) (adapt : LocalAdaptedFrames S U E V) :
    HasLocalCharts I f S U := by
  obtain ⟨L,hL⟩ := LocalAddition.exists_log (M := M) (I := I)
  obtain ⟨T,_,_,A,h,ha⟩ := LocalAddition.exists_family hL adapt
  exact ⟨T,E,V,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,h.centered,L,h.smooth,h.joint,h.common,
    h.adapted ha,frames,hL.smoothLog,h.regularRow_holder hf⟩

end OneSided.AnosovSplitting
