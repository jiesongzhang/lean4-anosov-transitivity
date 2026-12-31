module

public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import Mathlib.Topology.IsLocalHomeomorph
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Translation charts on a quotient of a vector space

The local inverse branches of a surjective local homeomorphism form
a smooth atlas when the cover map is additive. In a chart each branch
differs from the identity by a locally constant translation.
-/

@[expose] public section
noncomputable section
open Manifold Function Set Filter Topology
open scoped ContDiff
namespace OneSided.FlatTorus

variable {W X : Type} [NormedAddCommGroup W]
    [TopologicalSpace X] [AddCommGroup X] {q : W → X}

structure TranslationAtlas (q : W → X) [ChartedSpace W X] : Prop where
  add : ∀ u v, q (u+v) = q u + q v
  charts : ∀ e ∈ atlas W X, (⇑e.symm) = q

theorem translation_charts (ha : ∀ u v, q (u+v) = q u + q v)
    (hs : Surjective q) (hl : IsLocalHomeomorph q) :
    ∃ _ : ChartedSpace W X, TranslationAtlas q := by
  have h (x : X) : ∃ e : OpenPartialHomeomorph X W, x ∈ e.source ∧ (⇑e.symm) = q := by
    obtain ⟨u,rfl⟩ := hs x
    obtain ⟨e,he,hq⟩ := hl u
    exact ⟨e.symm,hq.symm ▸ e.map_source he,hq.symm⟩
  choose e he hq using h
  let C : ChartedSpace W X :=
    { atlas := {e | (⇑e.symm) = q}
      chartAt := e
      mem_chart_source := he
      chart_mem_atlas := hq }
  exact ⟨C,ha,fun _ h => h⟩

namespace TranslationAtlas
variable [ChartedSpace W X] (Q : TranslationAtlas q) {e : OpenPartialHomeomorph X W}
include Q

theorem branch (x : X) : (⇑(chartAt W x).symm) = q :=
  Q.charts _ (chart_mem_atlas W x)

theorem section_eq (he : e ∈ atlas W X) {x : X} (hx : x ∈ e.source) : q (e x) = x := by
  rw [← Q.charts e he]
  exact e.left_inv hx

theorem section_at (x : X) : q (chartAt W x x) = x :=
  Q.section_eq (chart_mem_atlas W x) (mem_chart_source W x)


theorem local_translation (he : e ∈ atlas W X) {z : W} (hz : q z ∈ e.source) :
    (e ∘ q) =ᶠ[𝓝 z] (fun t => t + (e (q z) - z)) := by
  let a := e (q z) - z
  have ha : z+a = e (q z) := by unfold a; abel
  have hq : q a = 0 := by
    apply add_left_cancel (a := q z)
    rw [← Q.add,ha,Q.section_eq he hz,add_zero]
  have ht : z+a ∈ e.target := ha.symm ▸ e.map_source hz
  have hu : ContinuousAt (fun t => t+a) z := continuousAt_id.add continuousAt_const
  filter_upwards [hu.eventually (e.open_target.mem_nhds ht)] with t h
  change e (q t) = t+a
  have h' := e.right_inv h
  rw [Q.charts e he,Q.add,hq,add_zero] at h'
  exact h'

theorem manifold [NormedSpace ℝ W] : IsManifold 𝓘(ℝ,W) ∞ X := by
  apply isManifold_of_contDiffOn
  intro e e' he he' z hz
  have hz' : e.symm z ∈ e'.source := hz.1.2
  rw [Q.charts _ he] at hz'
  have h := Q.local_translation he' hz'
  have hc : ContDiffAt ℝ ∞ (e' ∘ q) z :=
    (contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq h
  have heq : (fun t => 𝓘(ℝ,W) ((e.symm.trans e') (𝓘(ℝ,W).symm t))) = e' ∘ q := by
    change (fun t => e' (e.symm t)) = _
    rw [Q.charts _ he]
    rfl
  exact (heq.symm ▸ hc).contDiffWithinAt

end TranslationAtlas
end OneSided.FlatTorus

