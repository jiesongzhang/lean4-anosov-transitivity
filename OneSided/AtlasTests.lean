module

public import OneSided.DiskExtension
public import OneSided.FrameEstimates
public import OneSided.HolonomyChart

/-!
# Testing a rescaled patch with an atlas fixed in advance

The disk is extended by its brackets. Its source and target measures are
constructed from the atlas. The differential test below is pointwise and
concerns only the normalized derivative at the short unstable leg.
-/

@[expose] public section

open Function Filter Metric Set Topology MeasureTheory Module
open scoped OneSided.OrbitLeaf
namespace OneSided

variable {M E : Type} [MetricSpace M] [CompactSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] {f : M ≃ₜ M} {N : ℕ}
    {A : PathAtlas (power f N)} {U : PathAtlas (power f N).symm}
    {C : Cocycle (⇑f) E}

/-- A single family of leaf coordinates for the stable direction. -/
structure TangentAtlas (D : LeafDifferential A C) where
  ρ : ℝ
  pos : 0 < ρ
  small : ρ ≤ 1/16
  chart : ∀ y, OrbitLeaf A y → OpenPartialHomeomorph E (OrbitLeaf A y)
  frames : ∀ y, LeafFrames (chart y) ρ
  tangent : ∀ y z, D.TangentChart z (chart y z)

namespace TangentAtlas

variable [BorelSpace E] {D : LeafDifferential A C}
    (K : TangentAtlas D)

noncomputable def basis (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : (Fin (finrank ℝ E) → ℝ) ≃L[ℝ] E :=
  (Module.finBasis ℝ E).equivFun.symm.toContinuousLinearEquiv

noncomputable def cost (K : TangentAtlas D) : ℝ :=
  LeafFrames.cost Measure.addHaar (basis E) K.ρ

theorem cost_ge (K : TangentAtlas D) : 2 ≤ K.cost := le_max_left _ _

variable [Nontrivial E] {S : DiskScales C A U} (a : RescaledPatch S)

theorem realization (hr : S.ρ = K.ρ) (hC : S.cost = K.cost)
    (G : OrbitLeaf A a.y → OrbitLeaf A a.target) (hG : Measurable G)
    (he : EqOn G a.out (closedBall a.x a.u))
    (hc : ContinuousOn G (closedBall a.x a.u))
    (h : ∀ z ∈ closedBall a.x a.u, ∃ T : E ≃L[ℝ] E,
      HasStrictFDerivAt ((K.chart a.target (G z)).symm ∘ G ∘ K.chart a.y z)
        T.toContinuousLinearMap 0 ∧
      distortion (a.atShortLeg z T) ≤ 2 ∧ ‖(a.atShortLeg z T).symm.toContinuousLinearMap‖ ≤ 2) :
    Nonempty a.Realization := by
  have hm : S.margin ≤ K.ρ := (min_le_right _ _).trans_eq hr
  have hu := (K.frames a.y).subdisk_radius a.mem
    ((lt_min_iff.mp a.small).2.trans_le (by linarith)) a.sub
  choose! T hT hB using h
  let P := (K.frames a.y).disk (K.frames a.target) Measure.addHaar (basis E)
    a.radius hu rfl hc T hT
  have hb : 2 ≤ S.cost := K.cost_ge.trans_eq hC.symm
  refine ⟨⟨G,he,P,?_,fun z hz => ⟨(hB z hz).1.trans hb,(hB z hz).2.trans hb⟩⟩⟩
  rw [hr,hC]
  exact (K.frames a.y).estimates (K.frames a.target) Measure.addHaar (basis E)
    a.radius hu rfl hc T hT K.small (OrbitLeaf.segments _ _) (OrbitLeaf.segments _ _) hG

end TangentAtlas
end OneSided
