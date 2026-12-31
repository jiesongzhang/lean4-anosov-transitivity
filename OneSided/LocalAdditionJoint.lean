module

public import OneSided.LocalAdditionDerivative
public import OneSided.LocalAdditionParameters
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The centered parametrizations have jointly continuous derivatives

The base coordinate and the matrix of the frame are continuous
parameters in a Euclidean C² expression. The reference chart used
for measuring the derivative need not be the patch chart.
-/

@[expose] public section
noncomputable section
open Manifold Bundle Function Filter Set Topology
open scoped ContDiff
namespace OneSided.LocalAddition

namespace Patch
variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H} [I.Boundaryless]
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {L : ∀ x : M, M → TangentSpace I x}
    {D : Patch M W Z} {y : M}

def data (D : Patch M W Z) (I : ModelWithCorners ℝ W H) (y : M) :
    W × (Z →L[ℝ] W) := (extChartAt I D.a y,D.Q y)

def invData (D : Patch M W Z) (I : ModelWithCorners ℝ W H) (y : M) :
    W × (W →L[ℝ] Z) := (extChartAt I D.a y,(D.Q y).symm)

def out (D : Patch M W Z) (t : (W × (Z →L[ℝ] W)) × Z) : W :=
  D.P (t.1.1,t.1.2 t.2)

def chartMap (D : Patch M W Z) (I : ModelWithCorners ℝ W H) (b : M) :
    (W × (Z →L[ℝ] W)) × Z → W :=
  (extChartAt I b ∘ (extChartAt I D.a).symm) ∘ D.out

namespace Good
omit [I.Boundaryless] in
theorem data (h : D.Good I L y) : ContinuousAt (D.data I) y :=
  (chart_smooth h.source).continuousAt.prodMk h.frame

omit [I.Boundaryless] in
theorem invData [CompleteSpace Z] (h : D.Good I L y) : ContinuousAt (D.invData I) y := by
  have hc : ContinuousAt (fun x => ((D.Q x).symm : W →L[ℝ] Z)) y := by
    simpa only [Function.comp_def,ContinuousLinearMap.inverse_equiv] using!
      (contDiffAt_map_inverse (n := 1) (D.Q y)).continuousAt.comp
        (f := fun x => (D.Q x : Z →L[ℝ] W)) (x := y) h.frame
  exact (chart_smooth h.source).continuousAt.prodMk hc

omit [I.Boundaryless] in
theorem out_center (h : D.Good I L y) :
    D.out (D.data I y,0) = extChartAt I D.a y := by
  simp only [out,Patch.data,map_zero,h.inv.center]

omit [I.Boundaryless] in
theorem out_smooth (h : D.Good I L y) :
    ContDiffAt ℝ 2 D.out (D.data I y,0) := by
  let F (t : (W × (Z →L[ℝ] W)) × Z) := (t.1.1,t.1.2 t.2)
  have hf : ContDiff ℝ 2 F := (contDiff_fst.comp contDiff_fst).prodMk
    ((contDiff_snd.comp contDiff_fst).clm_apply contDiff_snd)
  have hc : ContDiffAt ℝ 2 D.P (F (D.data I y,0)) := by
    simpa only [F,Patch.data,map_zero] using! h.inv.smooth
  exact hc.comp (f := F) _ hf.contDiffAt

theorem chart_parametric (h : D.Good I L y) {b : M} (hb : y ∈ (extChartAt I b).source) :
    Parametric (fun x => extChartAt I b ∘ D.φ I x) (D.data I) (D.chartMap I b) y := by
  refine ⟨h.data,?_,Eventually.of_forall (fun _ => rfl)⟩
  have ht : ContDiffAt ℝ 2 (extChartAt I b ∘ (extChartAt I D.a).symm)
      (D.out (D.data I y,0)) := by
    rw [h.out_center]
    exact (transition h.source hb).of_le (by simp)
  exact ht.comp (f := D.out) _ h.out_smooth

end Good
end Patch
end OneSided.LocalAddition
