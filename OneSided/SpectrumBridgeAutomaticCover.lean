module

public import OneSided.AffineRealization
public import OneSided.SpectrumBridgeAutomatic
public import OneSided.ProductCoverShadow

/-!
# Hyperbolicity and conjugacy of the realized deck automorphism

The quantitative product estimates imply that the affine realization
is hyperbolic, without any spectral assumption on its linear part.
-/

@[expose] public section
open Function
namespace OneSided.ProductCover.HasQuantitativePower
open LogCoordinates

variable {W G : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group.IsNilpotent G]
    {M : Type} [MetricSpace M] [CompactSpace M] [PreconnectedSpace M]
    {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {p : X → M} {f : M ≃ₜ M} {F : X ≃ₜ X}
    (H : HasQuantitativePower f) (hb : SimplyConnectedBasis M)
    (hp : IsCoveringMap p) (ho : Surjective p) (hf : Semiconj p F f)
    (D : AffineDeck G (deck p)) (R : D.Normalizing) (J : GroupChart W G)
    (hk : D.Cocompact) (act : ∀ g x, F (g • x) = R.φ g • F x)

include H hb hp hf J hk act

omit [Group.IsNilpotent G] in
theorem automatic_hyperbolic : R.Hyperbolic J := by
  let _ := D.metric J
  let _ := D.action
  have : IsIsometricSMul (deck p) G := D.metric_deck J
  have : IsIsometricSMul G G := D.metric_left J
  have : ProperSpace G := D.metric_proper J
  obtain ⟨B⟩ := D.orbitNet J hk
  have hu := H.uniform_bound hb hp hf act B (U := R.lift) R.equivariant
  exact SpectrumBridge.automatic_affine (J.linearPart R.L) J.Exp (J.linearPart_exp R.L)
    R.offset R.lift_apply hu

theorem automatic_on_cover :
    ∃ T : X ≃ₜ G, Semiconj T F R.lift ∧ ∀ (g : deck p) x, T (g • x) = D.act g (T x) :=
  H.affine_on_cover hb hp hf D R J hk (H.automatic_hyperbolic hb hp hf D R J hk act) act

include ho in
theorem automatic_quotient :
    ∃ T : M ≃ₜ D.Space, Semiconj T f R.induced :=
  H.affine_quotient hb hp ho hf D R J hk (H.automatic_hyperbolic hb hp hf D R J hk act) act

end OneSided.ProductCover.HasQuantitativePower
