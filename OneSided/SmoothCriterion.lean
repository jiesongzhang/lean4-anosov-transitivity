module

public import OneSided.CenteredMixing
public import OneSided.LocalProjections

/-!
# One-sided mixing in local smooth coordinates

The projection estimates and the local addition are given separately.
In the length criterion the only vectors tested lie in the specified
stable spaces. No product charts on the leaves or uniform bounds on
their measures appear in the hypotheses.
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
    (proj : A.HolderProjection E) (smoothLog : AnosovSplitting.SmoothLog I log)
    (hd : C.RegularRow I log f)
    (hf : ContMDiff I I 1 f) (hi : ContMDiff I I 1 f.symm)

include h hj hl A ha proj smoothLog hd hf hi

theorem mixing_of_projection
    (rate : stableSpace.Equation11 (hf.mdifferentiable one_ne_zero)
      (hi.mdifferentiable one_ne_zero)) : Mixing f :=
  C.mixing h hj hl A ha (A.projectedLog_of_holder proj smoothLog) hd hf hi rate

theorem mixing_of_lengths
    (good : ∀ x : M, ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧
      ∀ u ∈ S x, ∀ v ∈ S x, ‖mfderiv I I (f^[n]) x u‖ * ‖v‖ ≤
        Real.exp (ε * n) * (‖u‖ * ‖mfderiv I I (f^[n]) x v‖)) : Mixing f :=
  C.mixing_of_local_stretch h hj hl A ha (A.projectedLog_of_holder proj smoothLog) hd hf hi good

theorem all_large_periods [Nontrivial M]
    (rate : stableSpace.Equation11 (hf.mdifferentiable one_ne_zero)
      (hi.mdifferentiable one_ne_zero))
    {O : Set M} (ho : IsOpen O) (hne : O.Nonempty) :
    ∀ᶠ n : ℕ in atTop, ∃ p ∈ O, minimalPeriod f p = n :=
  C.prescribed_periods h hj hl A ha (A.projectedLog_of_holder proj smoothLog) hd hf hi rate ho hne

omit [FiniteDimensional ℝ W] in
theorem mixing_of_line (x : M) (hx : Module.finrank ℝ (S x) = 1) : Mixing f := by
  have hp := A.projectedLog_of_holder proj smoothLog
  have ht := C.transitive_of_line h hj hl A ha hp hd hf hi x hx
  obtain ⟨F,ha',hs,hj',⟨G⟩⟩ := C.realize h hj hl A ha hp hd
  exact mixing_of_shadowing_of_open_returns (A.topological hf hi ha' hs hj' G).2
    (openReturns_of_transitive ht)

end OneSided.CenteredFamily
