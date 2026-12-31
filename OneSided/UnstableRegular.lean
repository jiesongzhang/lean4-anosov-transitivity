module

public import OneSided.UnstableRegularAtlas

/-!
# Local C¹ regularity of the unstable bundle

In a fixed tangent trivialization, at each point the unstable spaces
are the images of a C¹ family of projections. The kernels are constant
in these coordinates, equal to the stable space at the center. Thus
the conclusion does not require differentiability of the stable
bundle. This is the bundle assertion of the local regularity lemma
in §2 of the paper.
-/

@[expose] public section
noncomputable section
open Manifold Bundle Function Filter Set Topology
open scoped ContDiff
namespace OneSided.UnstableRegular

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

lemma Graph.fixed_iff {C P F : W →L[ℝ] W} (h : Graph C P F) (v : W) :
    F v = v ↔ P v = v := by
  constructor
  · intro hv
    have he : P (F v) = F v := congrArg (fun T : W →L[ℝ] W => T v) h.image
    rwa [hv] at he
  · intro hv
    have he : F (P v) = P v := congrArg (fun T : W →L[ℝ] W => T v) h.fixed
    rwa [hv] at he

lemma Graph.zero_iff {C P F : W →L[ℝ] W} (h : Graph C P F) (v : W) :
    F v = 0 ↔ C v = 0 := by
  constructor
  · intro hv
    have he : C (F v) = C v := congrArg (fun T : W →L[ℝ] W => T v) h.base
    rw [hv,map_zero] at he
    exact he.symm
  · intro hv
    have he : F (C v) = F v := congrArg (fun T : W →L[ℝ] W => T v) h.kernel
    rw [hv,map_zero] at he
    exact he.symm

end OneSided.UnstableRegular

namespace OneSided.AnosovSplitting
open BundleHolder UnstableRegular

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H} [I.Boundaryless]
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [FiniteDimensional ℝ W] [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] [CompactSpace M]
    {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}

/-- The unstable bundle admits local C¹ projections with constant kernel.
The tangent space is expressed in the usual trivialization over the chart at `p`.
The assumptions are the original C² Anosov assumptions and stable distortion (1.1). -/
theorem unstable_contDiff (A : AnosovSplitting I f S U)
    (hf : ContMDiff I I 2 f) (hi : ContMDiff I I 2 f.symm)
    (rate : stableSpace.Equation11 (hf.mdifferentiable (by norm_num))
      (hi.mdifferentiable (by norm_num))) (p : M) :
    ∃ F : W → (W →L[ℝ] W), ContDiffAt ℝ 1 F (extChartAt I p p) ∧
      ∀ᶠ y in 𝓝 p,
        let P := F (extChartAt I p y)
        P*P = P ∧ (∀ v, P v = v ↔ write I p y v ∈ U y) ∧
          (∀ v, P v = 0 ↔ write I p p v ∈ S p) := by
  let : Nonempty M := ⟨p⟩
  obtain ⟨K⟩ := system A hf hi p
  obtain ⟨n,hn⟩ := (equation11_bunched A (hf.of_le one_le_two) (hi.of_le one_le_two)
    rate K.L).exists
  obtain ⟨F,hF,hg⟩ := K.graph (A := A) (hf := hf) (hi := hi) hn
  refine ⟨F,hF,?_⟩
  have hp := mem_domain I p
  have hc := (LocalAddition.chart_smooth (domain_iff.mp hp)).continuousAt
  filter_upwards [domain_nhds I p,hc.eventually hg] with y hy h
  refine ⟨h.idempotent,fun v => (h.fixed_iff v).trans ?_,fun v => (h.zero_iff v).trans ?_⟩
  · rw [Q_at A.split hy]
    exact coord_fixed (W := W) (X := TangentSpace I y) (A.split y).symm (read I p y) (write I p y) (write_read hy) (read_write hy) v
  · rw [Q_at A.split hp]
    exact coord_zero (W := W) (X := TangentSpace I p) (A.split p).symm (read I p p) (write I p p) (write_read hp) v

end OneSided.AnosovSplitting
