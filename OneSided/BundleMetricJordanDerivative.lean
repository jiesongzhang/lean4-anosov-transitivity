module

public import OneSided.BundleMetricJordanAtlas
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Smoothness and derivative of a map induced by a linear map

In translation coordinates the representative is affine with the
original linear part. The same computation gives the identity for all
tangent transition maps.
-/

@[expose] public section
noncomputable section
open Manifold Function Set Filter Topology
open scoped ContDiff
namespace OneSided.FlatTorus.TranslationAtlas

variable {W X : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace X] [AddCommGroup X] {q : W → X}
    [ChartedSpace W X] (Q : TranslationAtlas q)
    {f : X → X} {L : W →L[ℝ] W}

local notation "I" => 𝓘(ℝ,W)

include Q

theorem affine_germ (h : Semiconj q L f) (x : X) :
    ∃ c : W, writtenInExtChartAt I I x f =ᶠ[𝓝 (extChartAt I x x)] fun t => L t + c := by
  have hx : q (L (chartAt W x x)) ∈ (chartAt W (f x)).source := by
    rw [h _,Q.section_at]
    exact mem_chart_source _ _
  have ha := Q.local_translation (chart_mem_atlas W (f x)) hx
  refine ⟨chartAt W (f x) (q (L (chartAt W x x))) - L (chartAt W x x),?_⟩
  change ((chartAt W (f x)) ∘ f ∘ (chartAt W x).symm) =ᶠ[𝓝 (chartAt W x x)] _
  rw [Q.branch,show f ∘ q = q ∘ L from funext (fun v => (h v).symm)]
  exact ha.comp_tendsto (L.continuous.tendsto _)

theorem smooth (h : Semiconj q L f) (hf : Continuous f) : ContMDiff I I ∞ f := by
  intro x
  obtain ⟨c,hc⟩ := Q.affine_germ h x
  rw [contMDiffAt_iff]
  refine ⟨hf.continuousAt,?_⟩
  exact ((L.contDiff.contDiffAt.add contDiffAt_const).congr_of_eventuallyEq hc).contDiffWithinAt

theorem derivative (h : Semiconj q L f) (hf : Continuous f) (x : X) :
    mfderiv I I f x = (tangentSpaceCastModel I (f x)).symm.toContinuousLinearMap.comp
      (L.comp (tangentSpaceCastModel I x).toContinuousLinearMap) := by
  obtain ⟨c,hc⟩ := Q.affine_germ h x
  have hd : HasFDerivAt (writtenInExtChartAt I I x f) L (extChartAt I x x) :=
    (L.hasFDerivAt.add_const c).congr_of_eventuallyEq hc
  have hs : MDifferentiableAt I I f x := (Q.smooth h hf).mdifferentiable (by simp) x
  rw [mfderiv,ite_eq_left hs,show range (⇑I) = univ from range_id, fderivWithin_univ,hd.fderiv]

theorem coord_change [IsManifold I 1 X] {p x : X} (hx : x ∈ (chartAt W p).source) :
    (tangentBundleCore I X).coordChange (achart W p) (achart W x) x =
      (ContinuousLinearMap.id ℝ W) := by
  have hx' : q (chartAt W p x) ∈ (chartAt W x).source := by
    rw [Q.section_eq (chart_mem_atlas W p) hx]
    exact mem_chart_source _ _
  have he := Q.local_translation (chart_mem_atlas W x) hx'
  have hd : HasFDerivAt ((chartAt W x) ∘ q) (ContinuousLinearMap.id ℝ W) (chartAt W p x) :=
    ((hasFDerivAt_id _).add_const _).congr_of_eventuallyEq he
  rw [tangentBundleCore_coordChange_achart,show range (⇑I) = univ from range_id,
    fderivWithin_univ]
  change fderiv ℝ ((chartAt W x) ∘ (chartAt W p).symm) (chartAt W p x) = _
  rw [Q.branch,hd.fderiv]

end OneSided.FlatTorus.TranslationAtlas

