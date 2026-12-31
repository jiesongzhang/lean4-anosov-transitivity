module

public import OneSided.BundleHolderLocal
public import OneSided.LocalAdditionCoordinates

/-!
# Maps of class C¹ with locally Hölder derivative

Hölder estimates are required between two varying points. The exponent
is allowed to vary between coordinate neighborhoods, and so the
definition does not require the choice of a global exponent or metric.
-/

@[expose] public section
open Manifold Function Filter Topology
open scoped ContDiff
namespace OneSided
open BundleHolder

section Linear
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

structure COneHolderAt (f : E → F) (x : E) : Prop where
  c1 : ContDiffAt ℝ 1 f x
  deriv : LocalHolder (fderiv ℝ f) x

theorem COneHolderAt.of_two {f : E → F} {x : E} (h : ContDiffAt ℝ 2 f x) :
    COneHolderAt f x := by
  obtain ⟨K,s,hs,hK⟩ := (h.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
  refine ⟨h.of_le one_le_two,LocalHolder.of_lip K.coe_nonneg ?_⟩
  filter_upwards [prod_mem_nhds hs hs] with t ht
  exact hK.dist_le_mul _ ht.1 _ ht.2

end Linear

section Definition

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [TopologicalSpace M] [ChartedSpace H M]
    {f : M → M} {a b x : M}

structure COneHolder (I : ModelWithCorners ℝ W H) (f : M → M) : Prop where
  c1 : ContMDiff I I 1 f
  chart : ∀ {a b x : M}, x ∈ (extChartAt I a).source → f x ∈ (extChartAt I b).source →
    LocalHolder (fderiv ℝ (extChartAt I b ∘ f ∘ (extChartAt I a).symm)) (extChartAt I a x)

end Definition

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [I.Boundaryless] [IsManifold I ∞ M]
    {f : M → M} {a b x : M}

theorem COneHolder.inChart (hf : COneHolder I f)
    (ha : x ∈ (extChartAt I a).source) (hb : f x ∈ (extChartAt I b).source) :
    COneHolderAt (extChartAt I b ∘ f ∘ (extChartAt I a).symm) (extChartAt I a x) := by
  refine ⟨?_,hf.chart ha hb⟩
  have h : f ((extChartAt I a).symm (extChartAt I a x)) ∈ (extChartAt I b).source := by
    rwa [(extChartAt I a).left_inv ha]
  have h₁ : ContMDiffAt 𝓘(ℝ,W) I 1 (extChartAt I a).symm (extChartAt I a x) :=
    (LocalAddition.inverse_smooth ((extChartAt I a).map_source ha)).of_le (by simp)
  have h₂ : ContMDiffAt 𝓘(ℝ,W) I 1 (f ∘ (extChartAt I a).symm) (extChartAt I a x) :=
    (hf.c1 _).comp _ h₁
  exact contMDiffAt_iff_contDiffAt.mp
    (((LocalAddition.chart_smooth h).of_le (m := 1) (by simp)).comp
      (f := f ∘ (extChartAt I a).symm) _ h₂)

theorem COneHolder.of_two (hf : ContMDiff I I 2 f) : COneHolder I f :=
  ⟨hf.of_le one_le_two,fun ha hb =>
    (COneHolderAt.of_two (LocalAddition.transition_map hf ha hb)).deriv⟩

end OneSided

