module

public import OneSided.UnstableRegularStraighten
public import OneSided.BundleMetricDistance

/-!
# The unstable subbundle is C¹ for every compatible base distance
-/

@[expose] public section
noncomputable section
open Manifold Bundle Function Filter Set Topology
open scoped ContDiff
namespace OneSided.AnosovSplitting

open UnstableRegular BundleMetric

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H} [I.Boundaryless]
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [FiniteDimensional ℝ W] [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [CompactSpace M] [ConnectedSpace M]
    {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (A : AnosovSplitting I f S U)
    (hf : ContMDiff I I 2 f) (hi : ContMDiff I I 2 f.symm)
    (rate : stableSpace.Equation11 (hf.mdifferentiable (by norm_num))
      (hi.mdifferentiable (by norm_num)))

include A hf hi rate

set_option backward.isDefEq.respectTransparency false in
theorem unstable_straightening (p : M) : Nonempty (Straightening U p) := by
  have h₁ := hf.of_le one_le_two
  have h₂ := hi.of_le one_le_two
  have hu : StableRate I f :=
    (stableSpace.equation11_iff_stretch h₁ h₂
      (hf := hf.mdifferentiable (by norm_num)) (hi := hi.mdifferentiable (by norm_num))).mp rate
  have hsplit := A.split
  have hstable := A.stable
  have hunstable := A.unstable
  have hbounds := A.bounds
  let R : BundleMetric.Metric I M := inferInstance
  have hc : ContinuousMetric R := inferInstanceAs
    (IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x))
  have h : ∃ F : W → (W →L[ℝ] W), ContDiffAt ℝ 1 F (extChartAt I p p) ∧
      ∀ᶠ y in 𝓝 p,
        let P := F (extChartAt I p y)
        P*P = P ∧ (∀ v, P v = v ↔ BundleHolder.write I p y v ∈ U y) ∧
          (∀ v, P v = 0 ↔ BundleHolder.write I p p v ∈ S p) := by
    let _ : MetricSpace M := pathMetric hc
    let _ : IsRiemannianManifold I M := riemannian_pathMetric hc
    have A' : AnosovSplitting I f S U := ⟨hsplit,hstable,hunstable,hbounds⟩
    exact A'.unstable_contDiff hf hi
      ((stableSpace.equation11_iff_stretch h₁ h₂ (hf := hf.mdifferentiable (by norm_num))
        (hi := hi.mdifferentiable (by norm_num))).mpr hu) p
  obtain ⟨F,hF,hP⟩ := h
  exact straighten_of_projector hF hP

end OneSided.AnosovSplitting
