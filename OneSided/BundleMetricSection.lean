module

public import OneSided.BundleMetricPositive
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import OneSided.BundleMetricNorm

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


variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] (I : ModelWithCorners ℝ W H)
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [FiniteDimensional ℝ W] [CompactSpace M]

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 400000 in
theorem exists_smooth_metric {E : M → Type} [TopologicalSpace (TotalSpace W E)]
    [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
    [FiberBundle W E] [VectorBundle ℝ W E]
    (h : ∀ p : M, ∃ U ∈ 𝓝 p, ∃ A : (x : M) → E x →L[ℝ] E x →L[ℝ] ℝ,
      ContMDiffOn I (I.prod 𝓘(ℝ,W →L[ℝ] W →L[ℝ] ℝ)) ∞
        (fun y => TotalSpace.mk' (W →L[ℝ] W →L[ℝ] ℝ) y (A y)) U ∧
        ∀ y ∈ U, A y ∈ Positive (E y)) :
    Nonempty (ContMDiffRiemannianMetric I ∞ W E) := by
  let _ : ∀ x, IsTopologicalAddGroup (E x →L[ℝ] ℝ) := fun _ => inferInstance
  let _ : ∀ x, AddCommGroup (E x →L[ℝ] E x →L[ℝ] ℝ) :=
    fun _ => ContinuousLinearMap.addCommGroup
  let _ : ∀ x, Module ℝ (E x →L[ℝ] E x →L[ℝ] ℝ) := fun _ => ContinuousLinearMap.module
  obtain ⟨s,hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local
    (F_fiber := W →L[ℝ] W →L[ℝ] ℝ) (n := ⊤) I (fun x => E x →L[ℝ] E x →L[ℝ] ℝ)
    (fun x => Positive (E x)) (fun x => positive_convex _) h
  exact ⟨{ inner := fun x => s x
           symm := fun x => (hs x).1
           pos := fun x => positive_pos (hs x)
           isVonNBounded := fun x => positive_bounded (hs x)
           contMDiff := s.contMDiff }⟩

end OneSided.BundleMetric

