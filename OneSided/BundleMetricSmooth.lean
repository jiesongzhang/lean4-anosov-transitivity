module

public import OneSided.BundleMetricLocal
public import OneSided.BundleMetricSection

/-!
# Construction of an auxiliary smooth Riemannian metric

Apply the smooth section selection theorem to the convex sets of
positive forms in the fibers of the bundle of bilinear forms.
-/

@[expose] public section
noncomputable section
open Manifold Bundle Filter Topology
open scoped ContDiff
namespace OneSided.BundleMetric
open BundleHolder

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] (I : ModelWithCorners ℝ W H)
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [FiniteDimensional ℝ W] [CompactSpace M]

def SmoothMetric (R : Metric I M) : Prop :=
  let _ : Metric I M := R
  IsContMDiffRiemannianBundle I ∞ W (fun x : M => TangentSpace I x)

omit [FiniteDimensional ℝ W] [CompactSpace M] in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 420000 in
theorem bundle_of_smooth (g : ContMDiffRiemannianMetric I ∞ W (fun x : M => TangentSpace I x)) :
    ∃ R' : Metric I M, ContinuousMetric R' ∧ SmoothMetric I R' := by
  refine ⟨⟨g.toRiemannianMetric⟩,?_,?_⟩
  · let _ : RiemannianBundle (fun x : M => TangentSpace I x) :=
      ⟨g.toContinuousRiemannianMetric.toRiemannianMetric⟩
    exact inferInstanceAs (IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x))
  · let _ : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
    exact inferInstanceAs
      (IsContMDiffRiemannianBundle I ∞ W (fun x : M => TangentSpace I x))

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 480000 in
theorem smooth_auxiliary (R : Metric I M) :
    ∃ R' : Metric I M, ContinuousMetric R' ∧ SmoothMetric I R' := by
  let _ : Metric I M := R
  let _ : ∀ x : M, IsTopologicalAddGroup (TangentSpace I x →L[ℝ] ℝ) :=
    fun _ => inferInstance
  obtain ⟨g⟩ := exists_smooth_metric I (E := fun x : M => TangentSpace I x)
    (fun x => ⟨domain I x,domain_nhds I x,localForm I x,
      localForm_smooth I x,localForm_positive I x⟩)
  exact bundle_of_smooth I g

end OneSided.BundleMetric
