module

public import OneSided.DeckClassification

/-!
# Pointwise distortion, connectivity of orbits and classification

The distortion is for the original derivative restricted to the actual
dynamical stable subspace. The liminf is tested at every point.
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
    {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {p : X → M} {lift : X ≃ₜ X} (cov : IsCoveringMap p) (onto : Surjective p)
    (dyn : Semiconj p lift f)
    {Y B : Type*} [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
    [Group.IsNilpotent Y] [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    (D : AffineDeck Y (deck p)) (R : D.Normalizing) (J : LogCoordinates.GroupChart B Y)
    (compact : D.Cocompact) (hyp : R.Hyperbolic J)
    (act : ∀ g x, lift (g • x) = R.φ g • lift x)

include cov onto dyn compact hyp act

theorem classification_of_liminf
    (hlow : ∀ x : M, liminf (fun n : ℕ =>
      Real.log (FiberCocycle.condition (stableSpace.restriction
        (hf.mdifferentiable one_ne_zero) (hi.mdifferentiable one_ne_zero) n x)) / n) atTop = 0) :
    stableSpace.Equation11 (hf.mdifferentiable one_ne_zero) (hi.mdifferentiable one_ne_zero) ∧
    Mixing f ∧ (∀ O : Set M, IsOpen O → O.Nonempty →
      ∃ N : ℕ, ∀ n ≥ N, ∃ p ∈ O, minimalPeriod f p = n) ∧
    (∃ d : ℕ, ∀ x : M, PolynomialGrowth (FundamentalGroup M x) d) ∧
    (∃ T : M ≃ₜ D.Space, Semiconj T f R.induced) ∧
    (∃! x, R.offset * R.L x = x) ∧ (∀ x y : Y, Commute x y) ∧
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      Nonempty (TorusClassification f (Module.finrank ℝ B) (deck p ⧸ D.N) r) := by
  obtain ⟨rate,mix,periods⟩ :=
    C.consequences_of_liminf h hj hl A ha frames smoothLog hd hf hi hlow
  have hp := A.projectedLog_of_holder (A.holderProjection_of_frames frames) smoothLog
  have growth := C.fundamental_growth h hj hl A ha hp hd hf hi rate
  obtain ⟨conj,fix,-,ab,torus⟩ :=
    C.classification_of_deck_action h hj hl A ha hp hd hf hi cov onto dyn D R J compact hyp act rate
  exact ⟨rate,mix,periods,growth,conj,fix,ab,torus⟩

end OneSided.CenteredFamily
