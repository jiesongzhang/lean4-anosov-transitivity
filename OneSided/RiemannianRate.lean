module

public import OneSided.TangentMetric
public import OneSided.StableCoordinates
public import OneSided.HorizontalMetric

/-!
# The distortion rate of the actual stable derivative

The only metric input on the original horizontal charts is pointwise
normalization. Uniform conditioning in the full tangent space follows
from the ambient lower chart bound. The dimension identity allows us
to conclude that the full tangent map is onto.
-/

@[expose] public section
open Manifold Filter Topology Function Bundle Set Module

namespace OneSided.BlockCharts.HolderChords

variable {W H M E V : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [CompactSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsManifold I 1 M] [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {f : M ≃ₜ M} {B : BlockCharts f E V}
    {J : M → M → E ≃ₗᵢ[ℝ] E} (G : B.HolderChords J) (m : B.HorizontalMetric)
    (hd : finrank ℝ E + finrank ℝ V = finrank ℝ W)
    (hf : MDifferentiable I I f) (hi : MDifferentiable I I f.symm)
    (hc : ∀ x, MDifferentiableAt 𝓘(ℝ, E × V) I (B.φ x) 0)

include G m hd hf hc

theorem stable_space (x : M) :
    stableVectors I f x = range (fun u : E => B.tangent I x (u,0)) := by
  obtain ⟨_,_,hb⟩ := B.tangent_lower hc ((G.settings m).uniform_horizontal G)
  exact B.stableVectors_eq hf hc (B.horizontal_norm hc m) (B.tangent_surj hd hb) hb x

theorem distortion_eq (n : ℕ) (x : M) :
    FiberCocycle.condition (stableSpace.restriction hf hi n x) =
      distortion (B.stableDerivative n x) := by
  obtain ⟨_,_,hb⟩ := B.tangent_lower hc ((G.settings m).uniform_horizontal G)
  exact B.condition_restriction hf hi hc (B.horizontal_norm hc m) (B.tangent_surj hd hb) hb n x

theorem regular_stable (n : ℕ) :
    Continuous (fun x => FiberCocycle.condition (stableSpace.restriction hf hi n x)) := by
  simp only [G.distortion_eq m hd hf hi hc,B.stableDerivative_eq]
  exact (G.settings m).derivative.regular n

/-- The supremum in equation (1.1) is a maximum. -/
theorem stable_max [Nonempty M] (n : ℕ) :
    ∃ x, stableSpace.Ks hf hi n = FiberCocycle.condition (stableSpace.restriction hf hi n x) := by
  have h := G.regular_stable m hd hf hi hc n
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty h.continuousOn
  exact ⟨x,le_antisymm (ciSup_le (fun y => hx (mem_univ y)))
    (le_ciSup (isCompact_range h).bddAbove x)⟩

theorem rate_iff : stableSpace.Equation11 hf hi ↔ B.ZeroRate := by
  simp only [stableSpace.Equation11,stableSpace.Ks,ZeroRate,G.distortion_eq m hd hf hi hc]

theorem rate_iff_stretch [Nontrivial E] [Nonempty M] :
    stableSpace.Equation11 hf hi ↔ StableRate I f := by
  obtain ⟨_,_,hb⟩ := B.tangent_lower hc ((G.settings m).uniform_horizontal G)
  exact (G.rate_iff m hd hf hi hc).trans (G.stableRate_iff m hf hc
    (B.horizontal_norm hc m) (B.tangent_surj hd hb) hb).symm

end OneSided.BlockCharts.HolderChords
