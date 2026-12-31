module

public import OneSided.GraphCriterion
public import OneSided.StableHolder
public import OneSided.BlockDiagonal
public import OneSided.AmbientFrames
public import OneSided.Recenter

/-!
# Transitivity from the original ambient charts

All the hypotheses refer to the given metric, the one-step coordinate
maps and their derivatives, and the horizontal distortion rate. The
isometries between horizontal frames may vary with both endpoints.
-/

@[expose] public section

open Function Filter Metric Set Topology MeasureTheory

namespace OneSided.BlockCharts

variable {M E V : Type} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
    [Nontrivial M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {f : M ≃ₜ M} {B : BlockCharts f E V}
    {J : M → M → E ≃ₗᵢ[ℝ] E} (G : B.HolderChords J)
    (hm : B.UniformHorizontalMetric) (ht : B.StrictTransitions) (hb : B.BorelGerm)
    (h : B.ZeroRate)

include G hm ht hb h in
theorem HolderChords.slides :
    let D := G.settings hm.horizontal
    Nonempty (D.iterate.pair.Slides D.derivative) := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let D := G.settings hm.horizontal
  let F := B.stable_model.some.frameData hm ht hb
  exact D.hasSlides F (D.chords G) (D.chords_apply G) (D.chords_recenter G)
    (HolderChords.diagonalControl (H := D.frames) G) h

include G hm ht hb h in
theorem transitive_of_uniform_charts : Transitive f := by
  let D := G.settings hm.horizontal
  exact B.transitive_of_adapted D.lip D.inv J D.regular (G.slides hm ht hb h).some h

end OneSided.BlockCharts
