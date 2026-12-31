module

public import OneSided.BundleHolderAlphaInverse

/-!
# Checking Hölder differentiability in one chart per point

The source and target charts may be chosen independently. Smooth
changes of coordinates preserve the estimate. In particular, a
differentiable inverse needs no additional Hölder hypothesis.
-/

@[expose] public section
open Manifold Function Filter Topology
open scoped ContDiff
namespace OneSided.COneHolder

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [I.Boundaryless] [IsManifold I ∞ M]
    {f : M → M} {a b c d x : M}

theorem change_chart (hf : ContinuousAt f x)
    (ha : x ∈ (extChartAt I a).source) (hb : f x ∈ (extChartAt I b).source)
    (hc : x ∈ (extChartAt I c).source) (hd : f x ∈ (extChartAt I d).source)
    (h : COneHolderAt (extChartAt I b ∘ f ∘ (extChartAt I a).symm) (extChartAt I a x)) :
    COneHolderAt (extChartAt I d ∘ f ∘ (extChartAt I c).symm) (extChartAt I c x) := by
  let A := extChartAt I a ∘ (extChartAt I c).symm
  let B := extChartAt I d ∘ (extChartAt I b).symm
  let F := extChartAt I b ∘ f ∘ (extChartAt I a).symm
  have hA : COneHolderAt A (extChartAt I c x) :=
    .of_two ((LocalAddition.transition hc ha).of_le (by simp))
  have hB : COneHolderAt B (extChartAt I b (f x)) :=
    .of_two ((LocalAddition.transition hb hd).of_le (by simp))
  have eA : A (extChartAt I c x) = extChartAt I a x := by
    simp only [A,comp_apply,(extChartAt I c).left_inv hc]
  have eB : (F ∘ A) (extChartAt I c x) = extChartAt I b (f x) := by
    rw [comp_apply,eA]
    simp only [F,comp_apply,(extChartAt I a).left_inv ha]
  rw [← eA] at h
  rw [← eB] at hB
  apply (hB.comp _ (h.comp _ hA)).congr_of_eventuallyEq
  have ht : Tendsto (extChartAt I c).symm (𝓝 (extChartAt I c x)) (𝓝 x) := by
    simpa only [(extChartAt I c).left_inv hc] using
      (LocalAddition.inverse_smooth ((extChartAt I c).map_source hc)).continuousAt.tendsto
  filter_upwards [ht.eventually ((isOpen_extChartAt_source a).eventually_mem ha),
    ht.eventually (hf.eventually ((isOpen_extChartAt_source b).eventually_mem hb))] with y hy hz
  simp only [A,B,F,comp_apply,(extChartAt I a).left_inv hy,(extChartAt I b).left_inv hz]

theorem of_charts (hf : Continuous f)
    (h : ∀ x, ∃ a b, x ∈ (extChartAt I a).source ∧ f x ∈ (extChartAt I b).source ∧
      COneHolderAt (extChartAt I b ∘ f ∘ (extChartAt I a).symm) (extChartAt I a x)) :
    COneHolder I f := by
  have aux {a b x : M} (ha : x ∈ (extChartAt I a).source) (hb : f x ∈ (extChartAt I b).source) :
      COneHolderAt (extChartAt I b ∘ f ∘ (extChartAt I a).symm) (extChartAt I a x) := by
    obtain ⟨c,d,hc,hd,h'⟩ := h x
    exact change_chart hf.continuousAt hc hd ha hb h'
  refine ⟨fun x => contMDiffAt_iff.mpr ⟨hf.continuousAt,?_⟩,fun ha hb => (aux ha hb).deriv⟩
  exact (aux (mem_extChartAt_source x) (mem_extChartAt_source (f x))).c1.contDiffWithinAt

theorem of_preferred (hf : ContMDiff I I 1 f)
    (h : ∀ x, BundleHolder.LocalHolder
      (fderiv ℝ (extChartAt I (f x) ∘ f ∘ (extChartAt I x).symm)) (extChartAt I x x)) :
    COneHolder I f := by
  refine of_charts hf.continuous fun x => ⟨x,f x,mem_extChartAt_source x,
    mem_extChartAt_source (f x),?_,h x⟩
  have h' := (contMDiffAt_iff.mp (hf x)).2
  rwa [I.range_eq_univ,contDiffWithinAt_univ] at h'

theorem inverse [FiniteDimensional ℝ W] {f : M ≃ₜ M} (hf : COneHolder I f)
    (hi : MDifferentiable I I f.symm) : COneHolder I f.symm := by
  apply of_charts f.symm.continuous
  intro x
  have ha := mem_extChartAt_source (I := I) x
  have hb := mem_extChartAt_source (I := I) (f.symm x)
  refine ⟨x,f.symm x,ha,hb,?_⟩
  let F := extChartAt I x ∘ f ∘ (extChartAt I (f.symm x)).symm
  let G := extChartAt I (f.symm x) ∘ f.symm ∘ (extChartAt I x).symm
  have ht : Tendsto (extChartAt I x).symm (𝓝 (extChartAt I x x)) (𝓝 x) := by
    simpa only [(extChartAt I x).left_inv ha] using
      (LocalAddition.inverse_smooth ((extChartAt I x).map_source ha)).continuousAt.tendsto
  have h₁ := extChartAt_target_mem_nhds (I := I) x
  have h₂ := ht.eventually ((f.symm.continuous.tendsto x).eventually
    (extChartAt_source_mem_nhds (I := I) (f.symm x)))
  have hF : COneHolderAt F (G (extChartAt I x x)) := by
    simp only [G,comp_apply,(extChartAt I x).left_inv ha]
    exact hf.inChart hb (by rwa [f.apply_symm_apply])
  apply hF.of_right_inverse
  · filter_upwards [h₁,h₂] with y hy hz
    apply mdifferentiableAt_iff_differentiableAt.mp
    exact ((LocalAddition.chart_smooth hz).mdifferentiableAt (by simp)).comp y
      ((hi _).comp y ((LocalAddition.inverse_smooth hy).mdifferentiableAt (by simp)))
  · filter_upwards [h₁,h₂] with y hy hz
    simp only [F,G,comp_apply,(extChartAt I (f.symm x)).left_inv hz,f.apply_symm_apply,
      (extChartAt I x).right_inv hy,id_eq]

end OneSided.COneHolder
