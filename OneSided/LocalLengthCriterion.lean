module

public import OneSided.LocalLengthMetric
public import OneSided.BundleMetric

/-!
# From individual segments to uniform distortion

Each tolerance and each initial point may have its own good positive
length. There is no prior bound on these lengths. A continuous tangent
metric suffices for the implication to (1.1).
-/

@[expose] public section
open Manifold Bundle
open scoped ContDiff
namespace OneSided.BundleMetric

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [ConnectedSpace M]
    {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (hf : ContMDiff I I 2 f) (hi : ContMDiff I I 2 f.symm)
    {R : Metric I M} (hc : ContinuousMetric R) (hs : SmoothMetric I R)
    (A : splitting R f S U)
    (hlong : localLengths R (hf.mdifferentiable (by norm_num)) (hi.mdifferentiable (by norm_num)))

include hf hi hc hs A hlong

set_option backward.isDefEq.respectTransparency false in
theorem uniform_of_local :
    rate R (hf.mdifferentiable (by norm_num)) (hi.mdifferentiable (by norm_num)) := by
  let _ : Metric I M := R
  let _ : IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x) := hc
  let _ : IsContMDiffRiemannianBundle I ∞ W (fun x : M => TangentSpace I x) := hs
  change AnosovSplitting I f S U at A
  have h₁ := hf.of_le one_le_two
  have h₂ := hi.of_le one_le_two
  have hsplit := A.split
  have hstable := A.stable
  have hunstable := A.unstable
  have hbounds := A.bounds
  let _ : MetricSpace M := pathMetric hc
  let _ : IsRiemannianManifold I M := riemannian_pathMetric hc
  have A' : AnosovSplitting I f S U := ⟨hsplit,hstable,hunstable,hbounds⟩
  obtain ⟨T,E,V,_,_,_,_,_,_,_,_,C,log,h,hj,hl,ha,frames,smoothLog,hd⟩ :=
    A'.localCharts hf hi
  have hp := A'.projectedLog_of_holder (A'.holderProjection_of_frames frames) smoothLog
  have hu := C.equation11_of_lengths h hj hl A' ha hp hd h₁ h₂ hlong
  exact hu

end OneSided.BundleMetric

namespace OneSided.AnosovSplitting
open BundleMetric

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [R : RiemannianBundle (fun x : M => TangentSpace I x)]
    [hR : IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [CompactSpace M] [ConnectedSpace M]
    {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (A : AnosovSplitting I f S U)
    (hf : ContMDiff I I 2 f) (hi : ContMDiff I I 2 f.symm)

include A hf hi

theorem equation11_of_local_lengths
    (hl : stableSpace.LocalLengths (hf.mdifferentiable (by norm_num))
      (hi.mdifferentiable (by norm_num))) :
    stableSpace.Equation11 (hf.mdifferentiable (by norm_num)) (hi.mdifferentiable (by norm_num)) := by
  obtain ⟨R',hc,hs⟩ := smooth_auxiliary I R
  have hr : ContinuousMetric (I := I) (M := M) R := hR
  obtain ⟨K,hk⟩ := comparable hr hc
  apply (BundleMetric.equation11_iff (hf.of_le one_le_two) (hi.of_le one_le_two) hr hc
    (hf := hf.mdifferentiable (by norm_num)) (hi := hi.mdifferentiable (by norm_num))).mpr
  exact uniform_of_local hf hi hc hs (hk.splitting_of A) (hk.localLengths_of hl)

theorem equation11_of_pointwise_liminf
    (hl : ∀ x : M, Filter.liminf (fun n : ℕ =>
      Real.log (FiberCocycle.condition (stableSpace.restriction
        (hf.mdifferentiable (by norm_num)) (hi.mdifferentiable (by norm_num)) n x)) / n)
          Filter.atTop = 0) :
    stableSpace.Equation11 (hf.mdifferentiable (by norm_num)) (hi.mdifferentiable (by norm_num)) :=
  A.equation11_of_local_lengths hf hi
    (stableSpace.localLengths_of_liminf (hf.of_le one_le_two) (hi.of_le one_le_two) hl)

end OneSided.AnosovSplitting
