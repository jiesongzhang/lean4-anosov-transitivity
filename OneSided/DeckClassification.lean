module

public import OneSided.AffineRealization
public import OneSided.FundamentalGrowth
public import OneSided.ProductCoverTransfer

/-!
# Classification for an algebraically realized action on π₁

Only the automorphism induced by a lift is identified with the action
of an affine normalizer. Neither a topological conjugacy nor a map
between the two base spaces is required. The construction of this
hyperbolic representation of the group is a separate input.
-/

@[expose] public section
open Function Manifold Bundle MeasureTheory Filter
namespace OneSided
open ProductCover

namespace AnosovSplitting

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [RiemannianBundle (fun x : M => TangentSpace I x)]
    {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    [CompactSpace M] [ConnectedSpace M] {T E V : Type} [MetricSpace T] [CompactSpace T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {F : FrameAtlas M T E V} (A : AnosovSplitting I f S U)
    (hf : ContMDiff I I 1 f) (hi : ContMDiff I I 1 f.symm)
    (adapt : F.Adapted I S U) (smooth : F.Smooth I)
    [IsManifold I 1 M] (param : F.JointParam I) (G : F.Horizontal f)

include A hf hi adapt smooth param G

variable [FiniteDimensional ℝ W]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]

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

theorem classification_of_deck_action
    (rate : stableSpace.Equation11 (hf.mdifferentiable one_ne_zero)
      (hi.mdifferentiable one_ne_zero)) :
    (∃ T : M ≃ₜ D.Space, Semiconj T f R.induced) ∧
    (∃! x, R.offset * R.L x = x) ∧ Mixing f ∧ (∀ x y : Y, Commute x y) ∧
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      Nonempty (TorusClassification f (Module.finrank ℝ B) (deck p ⧸ D.N) r) := by
  have H := A.quantitativePower hf hi adapt smooth param G rate
  obtain ⟨T,hT⟩ := H.affine_quotient (basis_of_model I) cov onto dyn D R J compact hyp act
  exact ⟨⟨T,hT⟩,A.classification_of_infranil hf hi adapt smooth param G D R J T hT rate⟩

end AnosovSplitting

namespace CenteredFamily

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
    (hp : A.ProjectedLog E log) (hd : C.RegularRow I log f)
    (hf : ContMDiff I I 1 f) (hi : ContMDiff I I 1 f.symm)

include h hj hl A ha hp hd hf hi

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

theorem classification_of_deck_action
    (rate : stableSpace.Equation11 (hf.mdifferentiable one_ne_zero)
      (hi.mdifferentiable one_ne_zero)) :
    (∃ T : M ≃ₜ D.Space, Semiconj T f R.induced) ∧
    (∃! x, R.offset * R.L x = x) ∧ Mixing f ∧ (∀ x y : Y, Commute x y) ∧
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      Nonempty (TorusClassification f (Module.finrank ℝ B) (deck p ⧸ D.N) r) := by
  obtain ⟨F,ha',hs,hj',⟨G⟩⟩ := C.realize h hj hl A ha hp hd
  exact A.classification_of_deck_action hf hi ha' hs hj' G cov onto dyn D R J compact hyp act rate

end CenteredFamily

end OneSided
