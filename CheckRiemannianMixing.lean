import OneSided.PointwiseCriterion

/- Original tangent vectors, arbitrary open targets, and least periods. -/
open OneSided Manifold Function Bundle Set Filter Topology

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
    (proj : A.HolderProjection E) (smoothLog : AnosovSplitting.SmoothLog I log)
    (hd : C.RegularRow I log f)
    (hf : ContMDiff I I 1 f) (hi : ContMDiff I I 1 f.symm)

include h hj hl A ha proj smoothLog hd hf hi

example (good : ∀ x : M, ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧
      ∀ u ∈ S x, ∀ v ∈ S x, ‖mfderiv I I (f^[n]) x u‖ * ‖v‖ ≤
        Real.exp (ε * n) * (‖u‖ * ‖mfderiv I I (f^[n]) x v‖))
    (O P : Set M) (ho : IsOpen O) (hO : O.Nonempty) (ht : IsOpen P) (hP : P.Nonempty) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ p ∈ O, f^[n] p ∈ P :=
  eventually_atTop.mp
    (C.mixing_of_lengths h hj hl A ha proj smoothLog hd hf hi good O P ho hO ht hP)

example [Nontrivial M] (rate : stableSpace.Equation11 (hf.mdifferentiable one_ne_zero)
      (hi.mdifferentiable one_ne_zero))
    (O : Set M) (ho : IsOpen O) (hO : O.Nonempty) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ p ∈ O, minimalPeriod f p = n :=
  eventually_atTop.mp (C.all_large_periods h hj hl A ha proj smoothLog hd hf hi rate ho hO)

omit [FiniteDimensional ℝ W] in
example (x : M) (hx : Module.finrank ℝ (S x) = 1) : Mixing f :=
  C.mixing_of_line h hj hl A ha proj smoothLog hd hf hi x hx

#print axioms CenteredFamily.mixing_of_lengths
#print axioms CenteredFamily.mixing_of_projection
#print axioms CenteredFamily.mixing_of_line
#print axioms CenteredFamily.all_large_periods
#print axioms CenteredFamily.obstruction
#print axioms AnosovSplitting.mixing_of_unstable
#print axioms AnosovSplitting.mixing_of_liminf
#print axioms stableSpace.exponent_power

/- A joint statement with no separately assumed projection estimate. -/
omit proj in
example [Nontrivial M] (frames : AnosovSplitting.HolderFrames S U E V)
    (hlow : ∀ x : M, liminf (fun n : ℕ =>
      Real.log (FiberCocycle.condition (stableSpace.restriction
        (hf.mdifferentiable one_ne_zero) (hi.mdifferentiable one_ne_zero) n x)) / n) atTop = 0)
    (O : Set M) (ho : IsOpen O) (hO : O.Nonempty) :
    Mixing f ∧ ∃ N : ℕ, ∀ n ≥ N, ∃ p ∈ O, minimalPeriod f p = n := by
  have hc := C.consequences_of_liminf h hj hl A ha frames smoothLog hd hf hi hlow
  exact ⟨hc.2.1,hc.2.2 O ho hO⟩

#print axioms CenteredFamily.consequences_of_liminf
