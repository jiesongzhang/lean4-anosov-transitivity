module

public import OneSided.UnstableRegularGerm

/-!
# Normalized stable charts are C¹ maps into the ambient manifold
-/

@[expose] public section
noncomputable section
open Manifold Bundle Function Filter Set Topology
open scoped ContDiff
namespace OneSided.UnstableRegular

open scoped OneSided.OrbitLeaf
open BlockCharts

variable {M E V : Type} [MetricSpace M] [CompactSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : M ≃ₜ M} {N : ℕ} {B : BlockCharts f E V} {C : Cocycle (⇑f) E}
    {A : PathAtlas (power f N)} {D : LeafDifferential A C}
    (K : TangentAtlas D)
variable {W H : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [ChartedSpace H M] [IsManifold I ∞ M]

variable (P : B.StableModel) (hN : 0 < N)
    (hd : ∀ x y, D.coord x y = (P.coord x y).1)
    (hc : ∀ x : M, ContMDiffAt 𝓘(ℝ,E × V) I 1 (B.φ x) 0)
include hN hd hc

omit [FiniteDimensional ℝ E] in
theorem within_ambient_chart {x a : M} (z : OrbitLeaf A x) {t : E}
    (ht : t ∈ (K.chart x z).source) (hz : plaque K z t ∈ (extChartAt I a).source) :
    ∃ L : E →L[ℝ] W, HasStrictFDerivAt (extChartAt I a ∘ plaque K z) L t := by
  let Z := K.chart x z t
  obtain ⟨L,hL⟩ := centered_in_ambient_chart K P hN hd hc Z hz
  have h₀ : (K.chart x Z).symm Z = 0 := by
    have he := (K.chart x Z).left_inv (K.tangent x Z).1
    rw [(K.frames x).center] at he
    exact he
  have h' : HasStrictFDerivAt (extChartAt I a ∘ plaque K Z) L
      (((K.chart x Z).symm ∘ K.chart x z) t) := by
    rw [show ((K.chart x Z).symm ∘ K.chart x z) t = 0 from h₀]
    exact hL
  refine ⟨_,(h'.comp t ((K.frames x).transition z t ht)).congr_of_eventuallyEq ?_⟩
  filter_upwards [((K.chart x z).continuousAt ht).eventually
    ((K.chart x Z).eventually_right_inverse ((K.frames x).center_target Z))] with u hu
  simp only [comp_apply,plaque,hu]

omit [FiniteDimensional ℝ E] in
theorem plaque_smooth [I.Boundaryless] {x : M} (z : OrbitLeaf A x) :
    ContMDiffOn 𝓘(ℝ,E) I 1 (plaque K z) (K.chart x z).source := by
  intro t ht
  let a := plaque K z t
  have ha : a ∈ (extChartAt I a).source := mem_extChartAt_source _
  have hs : ∀ᶠ u in 𝓝 t, plaque K z u ∈ (extChartAt I a).source := by
    have h : ContinuousAt (plaque K z) t :=
      OrbitLeaf.continuous_pt.continuousAt.comp ((K.chart x z).continuousAt ht)
    apply h.eventually
    rw [extChartAt_source I]
    exact chart_source_mem_nhds H a
  have hr : ContDiffAt ℝ 1 (extChartAt I a ∘ plaque K z) t := by
    apply contDiffAt_of_jet
    filter_upwards [(K.chart x z).open_source.eventually_mem ht,hs] with u hu hu'
    obtain ⟨L,hL⟩ := within_ambient_chart K P hN hd hc z hu hu'
    exact ⟨L,jet_delta.mpr hL⟩
  have hi := (LocalAddition.inverse_smooth ((extChartAt I a).map_source ha)).of_le
    (m := 1) (by simp)
  apply ContMDiffAt.contMDiffWithinAt
  apply (hi.comp (f := extChartAt I a ∘ plaque K z) t
    (contMDiffAt_iff_contDiffAt.mpr hr)).congr_of_eventuallyEq
  filter_upwards [hs] with u hu
  exact ((extChartAt I a).left_inv hu).symm

end OneSided.UnstableRegular
