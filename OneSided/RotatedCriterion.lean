module

public import OneSided.GraphCriterion
public import OneSided.StableHolder
public import OneSided.BlockDiagonal
public import OneSided.HorizontalMetric
public import OneSided.HorizontalBorel

/-!
# Transitivity without measurable ambient frames

Uniform horizontal normalization follows from the pointwise condition.
A countable approximation supplies a rotation of the horizontal
coordinates with Borel lifts. In that frame the graph construction
applies, and the distortion of every iterate is unchanged.
-/

@[expose] public section
open Function Filter Metric Set Topology MeasureTheory
namespace OneSided.BlockCharts.HolderChords

variable {M E V : Type} [MetricSpace M] [CompactSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {f : M ≃ₜ M} {B : BlockCharts f E V} {J : M → M → E ≃ₗᵢ[ℝ] E}
  (G : B.HolderChords J)

include G in
/-- A single pointwise rotation works for every stable model. -/
theorem rotated_frames [Nonempty M] [MeasurableSpace M] [BorelSpace M]
    [MeasurableSpace E] [BorelSpace E] (hm : B.HorizontalMetric) (ht : B.StrictTransitions) :
    ∃ O : M → E ≃ₗᵢ[ℝ] E, ∀ Q : (B.conjugate O).StableModel, Nonempty Q.FrameData := by
  obtain ⟨O,hO⟩ := G.borel_conjugate B.stable_model.some
  refine ⟨O,fun Q => Q.frameData_of_point ?_ (ht.conjugate O) (Q.borel_from_horizontal (hO Q))⟩
  exact ((G.settings hm).uniform_horizontal G).conjugate O

variable [ConnectedSpace M] [Nontrivial M] [Nontrivial E]

include G in
/-- The horizontal metric is only tested at each fixed center.
No measurability of the chosen charts or frames is required. -/
theorem transitive (hm : B.HorizontalMetric) (ht : B.StrictTransitions) (h : B.ZeroRate) :
    Transitive f := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  obtain ⟨O,hO⟩ := G.rotated_frames hm ht
  let G' := G.conjugate O
  let D := G'.settings (hm.conjugate O)
  let F := (hO (B.conjugate O).stable_model.some).some
  exact D.transitive_of_graphs F (D.chords G') (D.chords_apply G')
    (D.chords_recenter G') (diagonalControl (H := D.frames) G')
    ((B.conjugate_zeroRate O).mpr h)

end OneSided.BlockCharts.HolderChords

namespace OneSided.BlockCharts

variable {M E V : Type} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {f : M ≃ₜ M} (B : BlockCharts f E V) {J : M → M → E ≃ₗᵢ[ℝ] E}

/-- On a nontrivial connected compact space there is a nontrivial
stable pair. Bringing that pair into the local graph produces a
nonzero horizontal parameter. -/
theorem nontrivial_horizontal [Nontrivial M] (G : B.HolderChords J)
    (m : B.HorizontalMetric) : Nontrivial E := by
  let D := G.settings m
  let P := B.stable_model.some
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  obtain ⟨y,hy,hn⟩ := D.A.partners D.U D.iterate.pair.fixed.shadowing x
  have h := (asymptotic_power_iff f D.iterate.positive y x).mp hy
  obtain ⟨n,h₁⟩ := eventually_atTop.mp (h.eventually_lt_const P.radius)
  let a := f^[n] x
  let b := f^[n] y
  have h₂ (i : ℕ) : dist (f^[i] a) (f^[i] b) < P.ρ := by
    rw [dist_comm]
    simpa only [iterate_add_apply] using h₁ (i+n) (by omega)
  have he : P.point a (P.coord a b).1 = b := by
    rw [StableModel.point,StableModel.graph,P.identify _ _ h₂]
    exact (P.lift _ _ (h₂ 0)).1
  refine ⟨(P.coord a b).1,0,fun h₃ => ?_⟩
  rw [h₃,P.point_zero] at he
  exact hn (f.injective.iterate n he.symm)

/-- Transitivity from the original local data, with neither a Borel
choice of frames nor a nonzero dimension assumption. -/
theorem transitive_of_local_charts (G : B.HolderChords J) (m : B.HorizontalMetric)
    (ht : B.StrictTransitions) (h : B.ZeroRate) : Transitive f := by
  rcases subsingleton_or_nontrivial M with hM | hM
  · apply transitive_iff.mpr
    rintro U V _ ⟨x,hx⟩ _ ⟨y,hy⟩
    exact ⟨0,x,hx,by rwa [Subsingleton.elim (f^[0] x) y]⟩
  let := B.nontrivial_horizontal G m
  exact G.transitive m ht h

end OneSided.BlockCharts
