module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Calculus in two arbitrary overlapping charts

Throughout we use boundaryless models. In particular inverse charts
are defined on open subsets of the ambient vector space, so all the
derivatives below are ordinary Fréchet derivatives.
-/

@[expose] public section
noncomputable section
open Manifold Bundle Function Filter Set Topology
open scoped ContDiff
namespace OneSided.LocalAddition

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H} [I.Boundaryless]
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {a b y : M} {u : W}

omit [I.Boundaryless] in
theorem chart_smooth (ha : y ∈ (extChartAt I a).source) :
    ContMDiffAt I 𝓘(ℝ,W) ∞ (extChartAt I a) y :=
  contMDiffOn_extChartAt.contMDiffAt ((chartAt H a).open_source.mem_nhds (by rwa [extChartAt_source I] at ha))

theorem inverse_smooth (hu : u ∈ (extChartAt I a).target) :
    ContMDiffAt 𝓘(ℝ,W) I ∞ (extChartAt I a).symm u :=
  (contMDiffOn_extChartAt_symm a).contMDiffAt ((isOpen_extChartAt_target a).mem_nhds hu)

theorem transition (ha : y ∈ (extChartAt I a).source)
    (hb : y ∈ (extChartAt I b).source) :
    ContDiffAt ℝ ∞ (extChartAt I b ∘ (extChartAt I a).symm) (extChartAt I a y) := by
  have h : (extChartAt I a).symm (extChartAt I a y) ∈ (extChartAt I b).source := by
    rwa [(extChartAt I a).left_inv ha]
  exact contMDiffAt_iff_contDiffAt.mp
    ((chart_smooth h).comp _ (inverse_smooth ((extChartAt I a).map_source ha)))

theorem transition_map {f : M → M} (hf : ContMDiff I I 2 f)
    (ha : y ∈ (extChartAt I a).source) (hb : f y ∈ (extChartAt I b).source) :
    ContDiffAt ℝ 2 (extChartAt I b ∘ f ∘ (extChartAt I a).symm) (extChartAt I a y) := by
  have h : f ((extChartAt I a).symm (extChartAt I a y)) ∈ (extChartAt I b).source := by
    rwa [(extChartAt I a).left_inv ha]
  have h₁ : ContMDiffAt 𝓘(ℝ,W) I 2 (extChartAt I a).symm (extChartAt I a y) :=
    (inverse_smooth ((extChartAt I a).map_source ha)).of_le (by simp)
  have h₂ : ContMDiffAt 𝓘(ℝ,W) I 2 (f ∘ (extChartAt I a).symm) (extChartAt I a y) :=
    (hf _).comp _ h₁
  exact contMDiffAt_iff_contDiffAt.mp
    (((chart_smooth h).of_le (m := 2) (by simp)).comp (f := f ∘ (extChartAt I a).symm) _ h₂)

theorem transition_derivative (ha : y ∈ (extChartAt I a).source)
    (hb : y ∈ (extChartAt I b).source) :
    HasFDerivAt (extChartAt I b ∘ (extChartAt I a).symm) (tangentCoordChange I a b y)
      (extChartAt I a y) := by
  have h := hasFDerivWithinAt_tangentCoordChange (I := I) (x := a) (y := b) (z := y) ⟨ha,hb⟩
  rwa [I.range_eq_univ,hasFDerivWithinAt_univ] at h

omit [I.Boundaryless] in
theorem to_from (ha : y ∈ (extChartAt I a).source)
    (hb : y ∈ (extChartAt I b).source) (v : W) :
    (trivializationAt W (TangentSpace I) b).continuousLinearMapAt ℝ y
      ((trivializationAt W (TangentSpace I) a).symmL ℝ y v) =
      tangentCoordChange I a b y v := by
  have ha' : y ∈ (chartAt H a).source := by rwa [extChartAt_source I] at ha
  have hb' : y ∈ (chartAt H b).source := by rwa [extChartAt_source I] at hb
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hb',
    TangentBundle.symmL_trivializationAt_eq_core ha']
  exact tangentCoordChange_comp (w := a) (x := y) (y := b) (z := y)
    (I := I) ⟨⟨ha,mem_extChartAt_source _⟩,hb⟩

omit [I.Boundaryless] in
theorem from_to (ha : y ∈ (extChartAt I a).source) (v : TangentSpace I y) :
    (trivializationAt W (TangentSpace I) a).symmL ℝ y
      ((trivializationAt W (TangentSpace I) a).continuousLinearMapAt ℝ y v) = v :=
  (trivializationAt W (TangentSpace I) a).symmL_continuousLinearMapAt
    (show y ∈ (chartAt H a).source by rwa [extChartAt_source I] at ha) _

end OneSided.LocalAddition
