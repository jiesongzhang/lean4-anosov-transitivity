module

public import OneSided.BundleMetricAuxiliary
public import OneSided.BundleMetricDistance
public import OneSided.BundleHolder

/-!
# Classification using the distance of the auxiliary metric

The metric induces the original topology. Thus mixing, the fundamental
group, and the conjugacy in the conclusion retain their original meaning.
-/

@[expose] public section
open Manifold Bundle
open scoped ContDiff
namespace OneSided.BundleMetric

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [ConnectedSpace M] [Nontrivial M]
    {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (hf : ContMDiff I I 2 f) (hi : ContMDiff I I 2 f.symm)
    {R : Metric I M} (hc : ContinuousMetric R) (hs : SmoothMetric I R)
    (A : splitting R f S U)
    (hr : rate R (hf.mdifferentiable (by norm_num)) (hi.mdifferentiable (by norm_num)))

include hf hi hc hs A hr

set_option backward.isDefEq.respectTransparency false in
theorem model_classification (growth : GrowthTheorem) :
    Mixing f ∧ ∃ (Δ : Type) (_ : Group Δ) (r : ℝ), 0 < r ∧ r < 1 ∧
      Nonempty (TorusClassification f (Module.finrank ℝ W) Δ r) := by
  let _ : Metric I M := R
  let _ : IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x) := hc
  let _ : IsContMDiffRiemannianBundle I ∞ W (fun x : M => TangentSpace I x) := hs
  change AnosovSplitting I f S U at A
  have h₁ := hf.of_le one_le_two
  have h₂ := hi.of_le one_le_two
  have hu : StableRate I f :=
    (stableSpace.equation11_iff_stretch h₁ h₂
      (hf := hf.mdifferentiable (by norm_num)) (hi := hi.mdifferentiable (by norm_num))).mp hr
  have hsplit := A.split
  have hstable := A.stable
  have hunstable := A.unstable
  have hbounds := A.bounds
  let _ : MetricSpace M := pathMetric hc
  let _ : IsRiemannianManifold I M := riemannian_pathMetric hc
  have A' : AnosovSplitting I f S U := ⟨hsplit,hstable,hunstable,hbounds⟩
  exact A'.smooth_paper_classification hf hi
    ((stableSpace.equation11_iff_stretch h₁ h₂ (hf := hf.mdifferentiable (by norm_num))
      (hi := hi.mdifferentiable (by norm_num))).mpr hu) growth

end OneSided.BundleMetric

