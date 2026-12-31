module

public import OneSided.UnstableRegularLeaves
public import OneSided.LocalAdditionCoordinates
public import OneSided.TangentMetric

/-!
# The germ of a normalized plaque in the ambient manifold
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

def plaque {x : M} (z : OrbitLeaf A x) (t : E) : M := (K.chart x z t).pt

variable (P : B.StableModel) (hN : 0 < N)
    (hd : ∀ x y, D.coord x y = (P.coord x y).1)

include hN hd

omit [FiniteDimensional ℝ E] in
theorem plaque_germ {x : M} (z : OrbitLeaf A x) :
    ∃ s : E → E × V, s 0 = 0 ∧ HasStrictFDerivAt s (ContinuousLinearMap.inl ℝ E V) 0 ∧
      plaque K z =ᶠ[𝓝 0] B.φ z.pt ∘ s := by
  let a := fun t => D.coord z.pt (K.chart x z t).pt
  have ha := K.tangent x z
  have he : a 0 = 0 := by
    rw [show a 0 = D.coord z.pt (K.chart x z 0).pt from rfl,ha.2.1,hd,P.coord_center]
    rfl
  refine ⟨P.graph z.pt ∘ a,by rw [comp_apply,he,P.graph_zero],?_,?_⟩
  · have hs : HasStrictFDerivAt (P.graph z.pt) (ContinuousLinearMap.inl ℝ E V) (a 0) := by
      rw [he]; exact P.strict_graph _
    exact hs.comp 0 ha.2.2
  · obtain ⟨r,hr,h⟩ := P.graph_cover hN A zero_lt_one
    filter_upwards [ha.tendsto.eventually (Metric.ball_mem_nhds z hr)] with t ht
    simp only [plaque,comp_apply,a,hd]
    exact (h x z _ ht).2.symm

variable {W H : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [ChartedSpace H M] [IsManifold I ∞ M]

variable (hc : ∀ x : M, ContMDiffAt 𝓘(ℝ,E × V) I 1 (B.φ x) 0)
include hc

omit [FiniteDimensional ℝ E] in
theorem centered_in_ambient_chart {x a : M} (z : OrbitLeaf A x)
    (hz : z.pt ∈ (extChartAt I a).source) :
    ∃ L : E →L[ℝ] W, HasStrictFDerivAt (extChartAt I a ∘ plaque K z) L 0 := by
  obtain ⟨s,hs,h₁,h₂⟩ := plaque_germ K P hN hd z
  have hh : B.φ z.pt 0 ∈ (extChartAt I a).source := by rw [B.center]; exact hz
  have h : ContDiffAt ℝ 1 (extChartAt I a ∘ B.φ z.pt) (s 0) := by
    rw [hs]
    exact contMDiffAt_iff_contDiffAt.mp
      (((LocalAddition.chart_smooth hh).of_le (m := 1) (by simp)).comp _ (hc z.pt))
  refine ⟨_,((h.hasStrictFDerivAt_fderiv one_ne_zero).comp _ h₁).congr_of_eventuallyEq ?_⟩
  filter_upwards [h₂] with t ht
  exact congrArg (extChartAt I a) ht.symm

omit [FiniteDimensional ℝ E] in
omit [IsManifold I ∞ M] in
theorem centered_tangent {x : M} (z : OrbitLeaf A x) (v : E) :
    tangentSpaceCast I (plaque K z 0) z.pt (mfderiv 𝓘(ℝ,E) I (plaque K z) 0 v) =
      B.tangent I z.pt (v,0) := by
  obtain ⟨s,hs,h₁,h₂⟩ := plaque_germ K P hN hd z
  have hg : HasMFDerivAt 𝓘(ℝ,E) 𝓘(ℝ,E × V) s 0 (ContinuousLinearMap.inl ℝ E V) :=
    hasMFDerivAt_iff_hasFDerivAt.mpr h₁.hasFDerivAt
  have h := mfderiv_comp_apply_of_eq (0 : E) ((hc z.pt).mdifferentiableAt one_ne_zero)
    hg.mdifferentiableAt hs v
  rw [hg.mfderiv,h₂.symm.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := I)] at h
  exact h

end OneSided.UnstableRegular
