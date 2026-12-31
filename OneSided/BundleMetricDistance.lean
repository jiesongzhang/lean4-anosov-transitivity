module

public import OneSided.BundleMetricNorm

/-!
# The distance associated to a continuous Riemannian metric

On a connected manifold the Riemannian extended distance is finite.
Its topology agrees by construction with the original one.
-/

@[expose] public section
noncomputable section
open Manifold Bundle Topology Set
namespace OneSided.BundleMetric

theorem finite_edist {X : Type*} [EMetricSpace X] [PreconnectedSpace X] (x y : X) :
    edist x y ≠ ⊤ := by
  rw [edist_comm,← lt_top_iff_ne_top,← _root_.Metric.mem_eball]
  exact isPreconnected_univ.subset_isClopen _root_.Metric.isClopen_eball_top
    ⟨x,mem_univ _,by simp⟩ (mem_univ y)

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [T3Space M] [PreconnectedSpace M]

abbrev pathMetric {R : Metric I M} (hR : ContinuousMetric R) : MetricSpace M :=
  let _ : Metric I M := R
  let _ : IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x) := hR
  let _ : EMetricSpace M := .ofRiemannianMetric I M
  EMetricSpace.toMetricSpace finite_edist

theorem riemannian_pathMetric {R : Metric I M} (hR : ContinuousMetric R) :
    let _ : Metric I M := R
    let _ : MetricSpace M := pathMetric hR
    IsRiemannianManifold I M := by
  let _ : Metric I M := R
  let _ : MetricSpace M := pathMetric hR
  exact ⟨fun _ _ => rfl⟩

end OneSided.BundleMetric

