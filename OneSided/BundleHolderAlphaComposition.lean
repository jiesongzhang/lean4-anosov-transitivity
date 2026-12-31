module

public import OneSided.BundleHolderAlphaOperations

/-!
# Composition and iteration in the class C¹ with locally Hölder derivative

The composition is checked in arbitrary charts at its endpoints. An
intermediate chart cancels on a neighborhood of the point in question.
-/

@[expose] public section
open Manifold Function Filter Topology
open scoped ContDiff
namespace OneSided
open BundleHolder

theorem COneHolderAt.congr_of_eventuallyEq
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} {x : E}
    (hf : COneHolderAt f x) (he : g =ᶠ[𝓝 x] f) : COneHolderAt g x := by
  refine ⟨hf.c1.congr_of_eventuallyEq he,hf.deriv.congr ?_⟩
  filter_upwards [he.symm.eventually_nhds] with y hy
  exact EventuallyEq.fderiv_eq hy

namespace COneHolder
variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [I.Boundaryless] [IsManifold I ∞ M]
    {f g : M → M}

theorem comp (hg : COneHolder I g) (hf : COneHolder I f) :
    COneHolder I (g ∘ f) := by
  refine ⟨hg.c1.comp hf.c1,?_⟩
  intro a b x ha hb
  have hc := mem_extChartAt_source (I := I) (f x)
  have h := hg.inChart hc hb
  let F := extChartAt I (f x) ∘ f ∘ (extChartAt I a).symm
  have hF : F (extChartAt I a x) = extChartAt I (f x) (f x) := by
    simp only [F,comp_apply,(extChartAt I a).left_inv ha]
  rw [← hF] at h
  have hd := h.comp _ (hf.inChart ha hc)
  suffices COneHolderAt (extChartAt I b ∘ g ∘ f ∘ (extChartAt I a).symm) (extChartAt I a x) from
    this.deriv
  apply hd.congr_of_eventuallyEq
  have ht : Tendsto (extChartAt I a).symm (𝓝 (extChartAt I a x)) (𝓝 x) := by
    simpa only [(extChartAt I a).left_inv ha] using
      (LocalAddition.inverse_smooth ((extChartAt I a).map_source ha)).continuousAt.tendsto
  filter_upwards [ht.eventually ((hf.c1.continuous.tendsto x).eventually
    (extChartAt_source_mem_nhds (I := I) (f x)))] with y hy
  simp only [F,comp_apply,(extChartAt I (f x)).left_inv hy]

theorem iterate (hf : COneHolder I f) (n : ℕ) : COneHolder I (f^[n]) := by
  induction n with
  | zero => exact of_two contMDiff_id
  | succ n ih => rw [iterate_succ]; exact ih.comp hf

end COneHolder
end OneSided
