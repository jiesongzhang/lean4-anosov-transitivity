module

public import OneSided.LocalLengthCriterion

/-!
# One segment at each point, a pointwise lower limit, and the uniform limit

The direct implication from (1.1) holds even when the initial point is
allowed to change with the length. The converse uses the Anosov estimates.
-/

@[expose] public section
open Manifold Bundle Filter Topology
open scoped ContDiff
namespace OneSided

theorem FiberCocycle.condition_zero_or_one {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : X ≃L[ℝ] Y) :
    FiberCocycle.condition A = 0 ∨ 1 ≤ FiberCocycle.condition A := by
  rcases subsingleton_or_nontrivial X with h|h
  · have hz : A.toContinuousLinearMap = 0 := by
      ext v
      rw [Subsingleton.elim v 0,map_zero,zero_apply]
    left
    rw [FiberCocycle.condition,hz,norm_zero,zero_mul]
  · right
    have he : A.symm.toContinuousLinearMap.comp A.toContinuousLinearMap =
        ContinuousLinearMap.id ℝ X := by
      ext v
      exact A.symm_apply_apply v
    rw [FiberCocycle.condition,mul_comm,← ContinuousLinearMap.norm_id (𝕜 := ℝ) (E := X),← he]
    exact ContinuousLinearMap.opNorm_comp_le _ _

namespace stableSpace
variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [RiemannianBundle (fun x : M => TangentSpace I x)]
    {f : M ≃ₜ M} {hf : MDifferentiable I I f} {hi : MDifferentiable I I f.symm}
    [CompactSpace M] [IsManifold I 1 M]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    (hc : ContMDiff I I 1 f) (hd : ContMDiff I I 1 f.symm)

include hc hd

theorem Equation11.moving (h : Equation11 hf hi) (x : ℕ → M) :
    Tendsto (fun n : ℕ => Real.log (FiberCocycle.condition (restriction hf hi n (x n))) / n)
      atTop (𝓝 0) := by
  have : Nonempty M := ⟨x 0⟩
  refine squeeze_zero (fun n ↦ ?_) (fun n ↦ ?_) h
  · apply div_nonneg _ (Nat.cast_nonneg _)
    rcases FiberCocycle.condition_zero_or_one (restriction hf hi n (x n)) with hz|ho
    · rw [hz, Real.log_zero]
    exact Real.log_nonneg ho
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rcases FiberCocycle.condition_zero_or_one (restriction hf hi n (x n)) with hz|ho
    · rw [hz,Real.log_zero]
      exact log_Ks_nonneg hc hd n
    exact Real.log_le_log (zero_lt_one.trans_le ho) (le_Ks hc hd n (x n))

end stableSpace

namespace AnosovSplitting
variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [R : RiemannianBundle (fun x : M => TangentSpace I x)]
    [hR : IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [CompactSpace M] [ConnectedSpace M]
    {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (A : AnosovSplitting I f S U)
    (hf : ContMDiff I I 2 f) (hi : ContMDiff I I 2 f.symm)

include A hf hi

theorem equation11_iff_pointwise_liminf :
    stableSpace.Equation11 (hf.mdifferentiable (by norm_num)) (hi.mdifferentiable (by norm_num)) ↔
    ∀ x : M, liminf (fun n : ℕ =>
      Real.log (FiberCocycle.condition (stableSpace.restriction
        (hf.mdifferentiable (by norm_num)) (hi.mdifferentiable (by norm_num)) n x)) / n)
          atTop = 0 := by
  refine ⟨fun h x ↦ ?_, A.equation11_of_pointwise_liminf hf hi⟩
  exact (h.moving (hf.of_le one_le_two) (hi.of_le one_le_two) (fun _ ↦ x)).liminf_eq

theorem equation11_iff_local_lengths :
    stableSpace.Equation11 (hf.mdifferentiable (by norm_num)) (hi.mdifferentiable (by norm_num)) ↔
    stableSpace.LocalLengths (hf.mdifferentiable (by norm_num)) (hi.mdifferentiable (by norm_num)) :=
  ⟨fun h ↦ stableSpace.localLengths_of_liminf (hf.of_le one_le_two) (hi.of_le one_le_two)
    ((A.equation11_iff_pointwise_liminf hf hi).mp h), A.equation11_of_local_lengths hf hi⟩

end AnosovSplitting
end OneSided
