module

public import OneSided.SpectrumBridgeVirtualClassification

/-!
# Pointwise one-sided distortion on virtually abelian manifolds

This version requires neither an algebraic model nor an assumed
passage from spatial growth to any Lie-group representation.
-/

@[expose] public section
open Manifold Filter Function Bundle Topology Set

namespace OneSided.CenteredFamily
variable {W H M T E V : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [MetricSpace T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : M ≃ₜ M} (C : CenteredFamily M T E V)
    {log : ∀ x : M, M → TangentSpace I x}
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [CompactSpace T]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [IsManifold I 1 M]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    (h : C.Smooth I) (hj : C.JointParam I) (hl : C.CommonLog I log)
    [CompactSpace M] [ConnectedSpace M] [FiniteDimensional ℝ W]
    {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (A : AnosovSplitting I f S U) (ha : C.Adapted I S U)
    (frames : AnosovSplitting.HolderFrames S U E V)
    (smoothLog : AnosovSplitting.SmoothLog I log)
    (hd : C.RegularRow I log f)
    (hf : ContMDiff I I 1 f) (hi : ContMDiff I I 1 f.symm)

include h hj hl A ha frames smoothLog hd hf hi

variable [Nontrivial M]

theorem classification_of_virtual_liminf
    (x : M) (B : Subgroup (FundamentalGroup M x)) [B.FiniteIndex] [IsMulCommutative B]
    (hlow : ∀ x : M, liminf (fun n : ℕ =>
      Real.log (FiberCocycle.condition (stableSpace.restriction
        (hf.mdifferentiable one_ne_zero) (hi.mdifferentiable one_ne_zero) n x)) / n) atTop = 0) :
    stableSpace.Equation11 (hf.mdifferentiable one_ne_zero) (hi.mdifferentiable one_ne_zero) ∧
    Mixing f ∧ (∀ O : Set M, IsOpen O → O.Nonempty →
      ∃ N : ℕ, ∀ n ≥ N, ∃ p ∈ O, minimalPeriod f p = n) ∧
    ∃ (n : ℕ) (Δ : Type) (_ : Group Δ) (r : ℝ),
      0 < r ∧ r < 1 ∧ Nonempty (TorusClassification f n Δ r) := by
  obtain ⟨rate,mix,periods⟩ :=
    C.consequences_of_liminf h hj hl A ha frames smoothLog hd hf hi hlow
  have hp := A.projectedLog_of_holder (A.holderProjection_of_frames frames) smoothLog
  exact ⟨rate,mix,periods,(C.classification_of_virtually_abelian h hj hl A ha hp hd hf hi
    x B rate).2⟩

end OneSided.CenteredFamily
