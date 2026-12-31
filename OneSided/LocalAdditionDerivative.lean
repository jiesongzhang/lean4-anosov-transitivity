module

public import OneSided.LocalAdditionPatch
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Derivative of the moving-origin parametrization

In the patch coordinates, the derivative of the inverse displacement
at the center is the identity. Thus the intrinsic derivative is the
prescribed tangent frame.
-/

@[expose] public section
noncomputable section
open Manifold Bundle Function Filter Set Topology
open scoped ContDiff
namespace OneSided.LocalAddition

namespace Patch.Good
variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H} [I.Boundaryless]
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {L : ∀ x : M, M → TangentSpace I x} {D : Patch M W Z} {y : M}

theorem chart_derivative (h : D.Good I L y) (hL : Regular I L) :
    HasFDerivAt (extChartAt I D.a ∘ D.φ I y) (D.Q y : Z →L[ℝ] W) 0 := by
  have hd := h.inv.section_derivative (hL.derivative D.a y h.source)
  have hc : HasFDerivAt (fun z => D.P (extChartAt I D.a y,D.Q y z))
      (D.Q y : Z →L[ℝ] W) 0 := by
    have hd' : HasFDerivAt (fun w => D.P (extChartAt I D.a y,w))
        (ContinuousLinearMap.id ℝ W) (D.Q y 0) := by rwa [map_zero]
    simpa only [ContinuousLinearMap.id_comp] using! hd'.comp 0 (D.Q y).hasFDerivAt
  refine hc.congr_of_eventuallyEq ?_
  have ht := ((continuous_const (y := y)).prodMk continuous_id).tendsto (0 : Z)
  exact (ht.eventually h.forward).mono (fun _ hv => hv.2.2.1)

set_option backward.isDefEq.respectTransparency false in
omit [I.Boundaryless] in
private theorem derivative_in_chart {g : Z → M} {a : M} {z : Z}
    (hg : MDifferentiableAt 𝓘(ℝ,Z) I g z) (ha : g z ∈ (chartAt H a).source) (v : Z) :
    fderiv ℝ (extChartAt I a ∘ g) z v =
      (trivializationAt W (TangentSpace I) a).continuousLinearMapAt ℝ (g z)
        (mfderiv 𝓘(ℝ,Z) I g z v) := by
  have he := mfderiv_comp_apply z (mdifferentiableAt_extChartAt ha) hg v
  rw [mfderiv_eq_fderiv] at he
  rw [TangentBundle.continuousLinearMapAt_trivializationAt ha]
  exact he

theorem derivative (h : D.Good I L y) (hL : Regular I L) (z : Z) :
    tangentSpaceCast I (D.φ I y 0) y (mfderiv 𝓘(ℝ,Z) I (D.φ I y) 0 z) =
      D.basis I y z := by
  have hp : MDifferentiableAt 𝓘(ℝ,Z) I (D.φ I y) 0 :=
    h.forward.self_of_nhds.1.mdifferentiableAt one_ne_zero
  have hs : D.φ I y 0 ∈ (extChartAt I D.a).source := by rw [h.center]; exact h.source
  have ha : D.φ I y 0 ∈ (chartAt H D.a).source := by rwa [extChartAt_source I] at hs
  have hd := derivative_in_chart hp ha z
  rw [(h.chart_derivative hL).fderiv] at hd
  have he : mfderiv 𝓘(ℝ,Z) I (D.φ I y) 0 z =
      (trivializationAt W (TangentSpace I) D.a).symmL ℝ (D.φ I y 0) (D.Q y z) := by
    simpa only [from_to hs] using!
      congrArg ((trivializationAt W (TangentSpace I) D.a).symmL ℝ (D.φ I y 0)) hd.symm
  rw [he,h.center]
  rfl

omit [I.Boundaryless] in
theorem basis_ψ (h : D.Good I L y) {w : M} (hw : w ∈ (extChartAt I D.a).source) :
    D.basis I y (D.ψ I L y w) = L y w := by
  rw [basis,ψ,(D.Q y).apply_symm_apply,expression_apply L h.source hw,from_to h.source]

end Patch.Good
end OneSided.LocalAddition
