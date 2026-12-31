module

public import OneSided.GraphFrames
public import OneSided.HolonomyChart

/-!
# Borel leaf charts normalized for the actual cocycle

The inverse germ of a graph frame is the horizontal component of the
ambient lift. Hence its composition with the parametrization is the
identity near the origin in the coordinates of the leaf differential.
-/

@[expose] public section

open Metric Filter Topology
open scoped OneSided.OrbitLeaf
namespace OneSided.BlockCharts.StableModel

variable {M E V : Type} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {g : M ≃ₜ M} {B : BlockCharts g E V} {P : B.StableModel}
  {N : ℕ} {A : PathAtlas (power g N)} {C : Cocycle (⇑g) E}
  (F : P.FrameData)

include F in
theorem FrameData.tangentFrames (hN : 0 < N) (D : LeafDifferential A C)
    (hD : ∀ x y, D.coord x y = (P.coord x y).1) :
    ∃ ρ > (0 : ℝ), ∀ x, ∃ c : OrbitLeaf A x → OpenPartialHomeomorph E (OrbitLeaf A x),
      Nonempty (LeafFrames c ρ) ∧ ∀ z, D.TangentChart z (c z) := by
  obtain ⟨ρ,hρ,h⟩ := F.frames hN A
  refine ⟨ρ,hρ,fun x => ?_⟩
  obtain ⟨c,⟨H⟩,_,ht⟩ := h x
  refine ⟨c,⟨H⟩,fun z => ?_⟩
  have hs : 0 ∈ (c z).source := H.source z (mem_ball_self (by positivity))
  apply D.tangentChart_of_eq hs (H.center z)
  filter_upwards [(c z).open_target.mem_nhds (H.center_target z)] with q hq
  rw [ht z q hq,hD,hD,P.coord_center]
  simp

end OneSided.BlockCharts.StableModel
