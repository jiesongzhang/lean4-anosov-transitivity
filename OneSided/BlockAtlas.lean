module

public import OneSided.BlockCharts
public import OneSided.AtlasTransitivity
public import OneSided.TangentCone

/-!
# From local coordinate derivatives to intrinsic local product

Neither a repeller nor any distortion bound is used. The three-time
comparison can come from a separate tangent estimate, or directly from
the same blocks when the contraction absorbs the chart constants.
-/

@[expose] public section
open Function Set Metric
namespace OneSided

variable {M S U : Type} [MetricSpace M] [CompactSpace M] {g : M ≃ₜ M}

/-- The geometric output used by the two measured atlases. -/
structure AtlasPair (g : M ≃ₜ M) where
  forward : PathAtlas g
  backward : PathAtlas g.symm
  fixed : FixedScale forward.toOrbitRates backward.toOrbitRates

namespace BlockCharts
variable [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U] (B : BlockCharts g S U)

include B in
/-- The construction of shadowing requires no rate comparison in the ambient metric. -/
theorem shadowing : Dynamics.HasTwoSidedShadowing g := by
  obtain ⟨R,_,C,_⟩ := B.boxes
  exact C.shadowing

/-- Derive the metric estimate on a neighborhood of the diagonal. -/
noncomputable def rates (hf : LocallyLipschitz g) (hi : LocallyLipschitz g.symm)
    (gap : B.Gap) : LocalHyperbolicity g := by
  apply Classical.choice
  obtain ⟨R,_,C,hA,hB,hq⟩ := B.boxes
  exact C.hyperbolic hf hi (by rw [hA,hB,hq]; exact gap)

include B in
theorem build_pair (D : LocalHyperbolicity g) : Nonempty (AtlasPair g) := by
  obtain ⟨R,_,C,_⟩ := B.boxes
  obtain ⟨V,_⟩ := C.reverse
  exact ⟨C.atlas D.forward (segments_closedBall _ _),
    V.atlas D.backward (segments_closedBall _ _), C.fixed D.forward D.backward⟩

/-- A separate estimate on the tangent splitting also suffices, with
no numerical comparison between the cross rate and chart constants. -/
noncomputable def pair_of_tangent
    (h : ∀ x, Nonempty (ExpandingChart (fun y => (g.symm y, g y)) x)) : AtlasPair g :=
  Classical.choice (B.build_pair (Classical.choice (LocalHyperbolicity.of_tangent h)))

/-- Both path atlases using just the one-step charts and local Lipschitz bounds. -/
noncomputable def pair (hf : LocallyLipschitz g) (hi : LocallyLipschitz g.symm)
    (gap : B.Gap) : AtlasPair g :=
  Classical.choice (B.build_pair (B.rates hf hi gap))

variable (hf : LocallyLipschitz g) (hi : LocallyLipschitz g.symm) (gap : B.Gap)
include hf hi gap

/-- A local product with the actual full stable classes as carriers. -/
theorem plaques :
    ∃ W : Plaques g, (∀ x, range (W.incl x) = Dynamics.stableSet g x) ∧
      LocalProduct g W.S W.o W.incl := by
  let A := B.pair hf hi gap
  let I := A.forward.paired A.backward B.shadowing
  refine ⟨A.forward.plaques I,fun x => ?_, A.forward.local_product I⟩
  rw [A.forward.range_eq I x]
  exact Set.ext fun y => (mem_stableSet_iff_asymptotic g x y).symm

/-- The local brackets inside any two prescribed intrinsic leaf balls.
The two leaves use the same chosen atlases at every radius. -/
theorem intersections :
    ∃ (A : PathAtlas g) (V : PathAtlas g.symm), ∀ r s : ℝ, 0 < r → 0 < s →
      ∃ ε : ℝ, 0 < ε ∧ ∀ x y, dist x y < ε →
        (leafBall (fun x z => Asymptotic g z x) A.leafDist x r ∩
          leafBall (fun y z => Asymptotic g.symm z y) V.leafDist y s).Nonempty := by
  let L := B.pair hf hi gap
  exact ⟨L.forward,L.backward,fun _ _ => L.forward.small_intersections L.backward B.shadowing⟩

end BlockCharts
end OneSided
