module

public import OneSided.GraphTransition
public import OneSided.AmbientLipschitz
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Changes of coordinates from local diffeomorphisms

For each short jump first lift the center, then use the actual local
inverse at that lift. The block germ identifies the resulting smooth
map with the prescribed transition on a neighborhood of the origin.
No parameter differentiability of the family of charts is used.
-/

@[expose] public section
open Manifold Filter Topology Function Metric Module

namespace OneSided.BlockCharts

variable {W H M E V : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : M ≃ₜ M} {B : BlockCharts f E V}

/-- Each chart is a local diffeomorphism on a ball of common size. -/
def LocalCoordinates (B : BlockCharts f E V) (I : ModelWithCorners ℝ W H) : Prop :=
  ∃ d > (0 : ℝ), ∀ x z, ‖z‖ < d → IsLocalDiffeomorphAt 𝓘(ℝ,E × V) I 1 (B.φ x) z

namespace LocalCoordinates

variable (hc : B.LocalCoordinates I)
include hc

theorem center (x : M) : IsLocalDiffeomorphAt 𝓘(ℝ,E × V) I 1 (B.φ x) 0 := by
  obtain ⟨_,hd,h⟩ := hc
  exact h x 0 ((norm_zero).trans_lt hd)

theorem dimension [IsManifold I 1 M] [Nonempty M] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ V] : finrank ℝ E + finrank ℝ V = finrank ℝ W := by
  obtain ⟨x⟩ := ‹Nonempty M›
  let T : (E × V) ≃L[ℝ] W :=
    (hc.center x).mfderivToContinuousLinearEquiv one_ne_zero
  exact finrank_prod.symm.trans T.toLinearEquiv.finrank_eq

variable [CompactSpace M]

theorem transitions (hf : ContMDiff I I 1 f) :
    ∃ r > (0 : ℝ), ∀ a x, dist (f a) x < r → ContDiffAt ℝ 1 (B.ψ a x) 0 := by
  obtain ⟨R,h⟩ := B.transition_bounds zero_lt_one
  obtain ⟨d,hd,hdiff⟩ := hc
  obtain ⟨δ,hδ,hl⟩ := B.small_lifts (half_pos (lt_min hd h.pos))
  refine ⟨min R δ,lt_min h.pos hδ,fun a x hax => ?_⟩
  obtain ⟨hR,hδ'⟩ := lt_min_iff.mp hax
  obtain ⟨w,hw,_,hw'⟩ := hl x (f a) ((dist_comm _ _).trans_lt hδ')
  have hs := lt_min_iff.mp (hw'.trans_lt (half_lt_self (lt_min hd h.pos)))
  have L := hdiff x w hs.1
  have hc₀ := (hdiff a 0 (norm_zero.trans_lt hd)).contMDiffAt
  have hu := L.contMDiffAt_localInverse
  rw [hw,← B.center a] at hu
  let p := L.localInverse ∘ (f ∘ B.φ a)
  have hp : ContMDiffAt 𝓘(ℝ,E × V) 𝓘(ℝ,E × V) 1 p 0 :=
    hu.comp 0 ((hf _).comp 0 hc₀)
  have he : f (B.φ a 0) = B.φ x w := by rw [B.center,hw]
  have hw₀ : p 0 = w := by
    change L.localInverse (f (B.φ a 0)) = w
    rw [he,L.localInverse_left_inv L.localInverse_mem_target]
  have hmem : p 0 ∈ ball 0 R := by rw [hw₀,mem_ball,dist_zero_right]; exact hs.2
  have hi := L.localInverse_eventuallyEq_right
  rw [← he] at hi
  apply contMDiffAt_iff_contDiffAt.mp
  apply hp.congr_of_eventuallyEq
  filter_upwards [closedBall_mem_nhds (0 : E × V) h.pos,
    hp.continuousAt.eventually (isOpen_ball.mem_nhds hmem),
    ((hf _).comp 0 hc₀).continuousAt.eventually hi] with z hz hpz hi'
  exact (h.step a x hR z hz (p z) (ball_subset_closedBall hpz)).mp hi'.symm

theorem strict (hf : ContMDiff I I 1 f) : B.StrictTransitions := by
  obtain ⟨r,hr,h⟩ := hc.transitions hf
  refine ⟨r,hr,fun a x hax => ?_⟩
  have h₁ := (h a x hax).fst
  exact ⟨_,h₁.hasStrictFDerivAt (h₁.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero⟩

end LocalCoordinates
end OneSided.BlockCharts
