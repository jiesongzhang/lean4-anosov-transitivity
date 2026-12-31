module

public import OneSided.LocalAdditionPartition
public import OneSided.BundleHolderFrames

/-!
# The common logarithm in Riemannian coordinates

The fixed linear change in the tangent space at a reference point
is the only difference between the ambient model chart used in the
averaging argument and the coordinates used for metric estimates.
-/

@[expose] public section
noncomputable section
open Manifold Bundle Function Filter Set Topology
open scoped ContDiff
namespace OneSided.LocalAddition

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H} [I.Boundaryless]
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]

omit [I.Boundaryless] in
theorem Regular.smoothLog {L : ∀ x : M, M → TangentSpace I x}
    (hL : Regular I L) : AnosovSplitting.SmoothLog I L := by
  intro x
  let P := (trivializationAt W (TangentSpace I) x).continuousLinearMapAt ℝ x
  let F := fun t : TangentSpace I x × TangentSpace I x => (P t.1,P t.2)
  have he (y : M) : P (MetricSpeed.coord I x y) = extChartAt I x y := by
    unfold P MetricSpeed.coord MetricSpeed.frame
    rw [comp_apply,to_from (mem_extChartAt_source x) (mem_extChartAt_source x),
      tangentCoordChange_self (mem_extChartAt_source x)]
  refine ⟨expression I L x ∘ F,?_,?_⟩
  · have hf : ContDiff ℝ 1 F :=
      (P.contDiff.comp contDiff_fst).prodMk (P.contDiff.comp contDiff_snd)
    have hn : ContDiffAt ℝ 1 (expression I L x)
        (F (MetricSpeed.coord I x x,MetricSpeed.coord I x x)) := by
      simp only [F,he]
      exact (hL.smooth x x (mem_extChartAt_source x)).of_le (by norm_num)
    exact hn.comp _ hf.contDiffAt
  have u := (isOpen_extChartAt_source (I := I) x).eventually_mem (mem_extChartAt_source x)
  filter_upwards [(continuous_fst.tendsto (x,x)).eventually u,
    (continuous_snd.tendsto (x,x)).eventually u] with t ht hv
  simp only [comp_apply,F,he,expression_apply L ht hv]

end OneSided.LocalAddition
