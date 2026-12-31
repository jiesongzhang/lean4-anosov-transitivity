module

public import OneSided.BundleMetricJordanDerivative
public import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# The flat metric on a translation quotient

A scalar product on the covering vector space gives the same constant
coordinate matrix in every quotient chart, because tangent transitions
are identities. Thus the metric and the linear frame are smooth.
-/

@[expose] public section
noncomputable section
open Manifold Bundle Function Set Filter Topology Bornology
open scoped ContDiff
namespace OneSided.FlatTorus.TranslationAtlas

variable {W X : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [TopologicalSpace X] [AddCommGroup X] {q : W → X}
    [ChartedSpace W X] (Q : TranslationAtlas q)
local notation "I" => 𝓘(ℝ,W)
variable [IsManifold 𝓘(ℝ,W) ∞ X]

include Q in
set_option backward.isDefEq.respectTransparency false in
theorem write_eq {p x : X} (hx : x ∈ (chartAt W p).source) (v : W) :
    (trivializationAt W (TangentSpace I) p).symm x v =
      (tangentSpaceCastModel I x).symm v := by
  have hh : x ∈ (trivializationAt W (TangentSpace I) p).baseSet := hx
  rw [← (trivializationAt W (TangentSpace I) p).symmL_apply (R := ℝ) hh]
  rw [TangentBundle.symmL_trivializationAt_eq_core hx,Q.coord_change hx]
  rfl

set_option backward.isDefEq.respectTransparency false in
def metric (Q : TranslationAtlas q) :
    ContMDiffRiemannianMetric I ∞ W (fun x : X => TangentSpace I x) where
  inner _ := (innerSL ℝ (E := W) : W →L[ℝ] W →L[ℝ] ℝ)
  symm _ _ _ := real_inner_comm _ _
  pos _ _ hv := real_inner_self_pos.2 hv
  isVonNBounded _ := (riemannianMetricVectorSpace W).isVonNBounded 0
  contMDiff := by
    intro p
    rw [contMDiffAt_section_iff]
    let b : W →L[ℝ] W →L[ℝ] ℝ := innerSL ℝ
    have hc : ContMDiffAt I 𝓘(ℝ,W →L[ℝ] W →L[ℝ] ℝ) ∞ (fun _ : X => b) p :=
      contMDiffAt_const
    apply hc.congr_of_eventuallyEq
    filter_upwards [chart_source_mem_nhds W p] with x hx
    have hh : x ∈ (trivializationAt W (TangentSpace I) p).baseSet := hx
    ext u v
    rw [hom_trivializationAt_apply]
    dsimp only
    rw [inCoordinates_apply_eq₂ hh hh (Set.mem_univ _),Q.write_eq hx,Q.write_eq hx]
    simp
    rfl

abbrev flat (Q : TranslationAtlas q) : RiemannianBundle (fun x : X => TangentSpace I x) :=
  ⟨Q.metric.toRiemannianMetric⟩

theorem norm_cast (Q : TranslationAtlas q) (x : X) (v : TangentSpace I x) :
    let _ := Q.flat
    ‖v‖ = ‖tangentSpaceCastModel I x v‖ := by
  let _ := Q.flat
  change ‖v‖ = ‖tangentSpaceCastModel I x v‖
  rw [norm_eq_sqrt_real_inner,norm_eq_sqrt_real_inner]
  rfl

end OneSided.FlatTorus.TranslationAtlas

