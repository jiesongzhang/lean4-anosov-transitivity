module

public import OneSided.ClassificationReduction
public import OneSided.PointwiseCriterion

/-!
# Theorem A with explicit geometric and group-theoretic inputs

The intended end-user statement is `CenteredFamily.theoremA`. The local
chart hypotheses and the two group theorems remain explicit. The growth
statement and mixing are independently available without either group
theorem, as in `analytic_conclusions` below.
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

theorem analytic_conclusions
    (rate : stableSpace.Equation11 (hf.mdifferentiable one_ne_zero)
      (hi.mdifferentiable one_ne_zero)) :
    Mixing f ∧ (∀ O : Set M, IsOpen O → O.Nonempty →
      ∃ N : ℕ, ∀ n ≥ N, ∃ p ∈ O, minimalPeriod f p = n) ∧
    (∃ d : ℕ, ∀ x : M, PolynomialGrowth (FundamentalGroup M x) d) := by
  have hp := A.projectedLog_of_holder (A.holderProjection_of_frames frames) smoothLog
  exact ⟨C.mixing h hj hl A ha hp hd hf hi rate,
    fun _ ho hn => eventually_atTop.mp (C.prescribed_periods h hj hl A ha hp hd hf hi rate ho hn),
    C.fundamental_growth h hj hl A ha hp hd hf hi rate⟩

theorem theoremA (growth : GrowthTheorem) (completion : CompletionTheorem)
    (rate : stableSpace.Equation11 (hf.mdifferentiable one_ne_zero)
      (hi.mdifferentiable one_ne_zero)) :
    Mixing f ∧ HasTorusModel f := by
  have hp := A.projectedLog_of_holder (A.holderProjection_of_frames frames) smoothLog
  obtain ⟨F,ha',hs,hj',⟨G⟩⟩ := C.realize h hj hl A ha hp hd
  exact A.classification_of_group_theorems hf hi ha' hs hj' G growth completion rate

theorem theoremA_of_liminf (growth : GrowthTheorem) (completion : CompletionTheorem)
    (hlow : ∀ x : M, liminf (fun n : ℕ =>
      Real.log (FiberCocycle.condition (stableSpace.restriction
        (hf.mdifferentiable one_ne_zero) (hi.mdifferentiable one_ne_zero) n x)) / n) atTop = 0) :
    stableSpace.Equation11 (hf.mdifferentiable one_ne_zero) (hi.mdifferentiable one_ne_zero) ∧
    Mixing f ∧ (∀ O : Set M, IsOpen O → O.Nonempty →
      ∃ N : ℕ, ∀ n ≥ N, ∃ p ∈ O, minimalPeriod f p = n) ∧
    (∃ d : ℕ, ∀ x : M, PolynomialGrowth (FundamentalGroup M x) d) ∧ HasTorusModel f := by
  obtain ⟨rate,mix,periods⟩ :=
    C.consequences_of_liminf h hj hl A ha frames smoothLog hd hf hi hlow
  exact ⟨rate,mix,periods,(C.analytic_conclusions h hj hl A ha frames smoothLog hd hf hi rate).2.2,
    (C.theoremA h hj hl A ha frames smoothLog hd hf hi growth completion rate).2⟩

end OneSided.CenteredFamily
