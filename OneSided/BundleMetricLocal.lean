module

public import OneSided.BundleMetricPositive
public import OneSided.BundleHolderChange
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Local smooth positive metrics

On each tangent trivialization, transport the scalar product at the
center to every other fiber. In the fixed trivialization the resulting
bilinear form is constant. The original metric need not vary smoothly.
-/

@[expose] public section
noncomputable section
open Manifold Bundle Filter Topology Set Function ContinuousLinearMap
open scoped ContDiff
namespace OneSided.BundleMetric
open BundleHolder

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] (I : ModelWithCorners ℝ W H)
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]

def localForm (p y : M) : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
  pullInner (carry I p y p)

theorem localForm_positive (p y : M) (hy : y ∈ domain I p) :
    localForm I p y ∈ Positive (TangentSpace I y) := by
  apply pullInner_positive (B := carry I p p y)
  intro v
  simp only [carry,ContinuousLinearMap.comp_apply,read_write (mem_domain I p),write_read hy]

set_option backward.isDefEq.respectTransparency false in
theorem localForm_coord (p y : M) (hy : y ∈ domain I p) :
    inCoordinates W (TangentSpace I) (W →L[ℝ] ℝ) (fun x => TangentSpace I x →L[ℝ] ℝ)
      p y p y (localForm I p y) = pullInner (write I p p) := by
  ext u v
  rw [inCoordinates_apply_eq₂ hy hy (Set.mem_univ _)]
  have he (w : W) : carry I p y p ((trivializationAt W (TangentSpace I) p).symm y w) =
      write I p p w := by
    rw [← (trivializationAt W (TangentSpace I) p).symmL_apply (R := ℝ) hy]
    exact congrArg (write I p p) (read_write hy w)
  simp [localForm,pullInner_apply,he]

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 100000 in
theorem localForm_smooth (p : M) :
    ContMDiffOn I (I.prod 𝓘(ℝ,W →L[ℝ] W →L[ℝ] ℝ)) ∞
      (fun y => TotalSpace.mk' (W →L[ℝ] W →L[ℝ] ℝ) y (localForm I p y)) (domain I p) := by
  let T := trivializationAt (W →L[ℝ] W →L[ℝ] ℝ)
    (fun y : M => TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ) p
  have ho : IsOpen (domain I p) := (trivializationAt W (TangentSpace I) p).open_baseSet
  have ht : domain I p ⊆ T.baseSet := fun _ hy => ⟨hy,hy,mem_univ _⟩
  apply (T.contMDiffOn_section_iff ho ht).mpr
  exact contMDiffOn_const.congr (fun y hy => localForm_coord I p y hy)

end OneSided.BundleMetric

