module

public import OneSided.AffineShadow
public import OneSided.UniversalConjugacy
public import OneSided.SpectrumBridgeGlobalShadow
public import OneSided.VectorModelNet
public import OneSided.VectorModelInfranil

/-!
# From hyperbolic affine realization of the deck action to conjugacy

The realization represents the action on the fundamental group. It
requires neither a map on the original manifold nor a homotopy or
semiconjugacy to the algebraic model. The construction uses a chosen
lift on any universal cover. An affine offset is allowed.
-/

@[expose] public section
noncomputable section
open Function Set Topology
namespace OneSided
open LogCoordinates ProductCover

variable {W G Γ : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group.IsNilpotent G] [Group Γ]

namespace LogCoordinates.GroupChart

def linearPart (J : GroupChart W G) (L : G ≃ₜ* G) : W ≃L[ℝ] W :=
  letI := J.lieRing
  letI := J.lieAlgebra
  J.toExponential.linear L

omit [IsTopologicalGroup G] [Group.IsNilpotent G] in
theorem linearPart_exp (J : GroupChart W G) (L : G ≃ₜ* G) :
    Semiconj J.Exp (J.linearPart L) L := by
  let _ := J.lieRing
  let _ := J.lieAlgebra
  exact J.toExponential.exp_linear L

end LogCoordinates.GroupChart

namespace AffineDeck
variable (D : AffineDeck G Γ)

/-- Cocompactness, stated as compact orbit representatives. -/
def Cocompact : Prop := ∃ K : Set G, IsCompact K ∧ ∀ y, ∃ g : Γ, ∃ x ∈ K, D.act g x = y

namespace Normalizing
variable {D} (R : D.Normalizing) (J : GroupChart W G)

/-- Ordinary hyperbolicity of the real linear part in exponential coordinates. -/
def Hyperbolic : Prop := LiftHyperbolic (J.linearPart R.L).toLinearEquiv.toLinearMap

theorem global_dynamics (hyp : R.Hyperbolic J) :
    letI := D.metric J
    BoundedExpansive R.lift ∧ GlobalShadow R.lift := by
  let _ := D.metric J
  have : IsIsometricSMul G G := D.metric_left J
  have : ProperSpace G := D.metric_proper J
  obtain ⟨sh,ex⟩ := SpectrumBridge.hyperbolic_dynamics (J.linearPart R.L) hyp
  exact ⟨J.affine_expansive (J.linearPart_exp R.L) R.lift_apply ex,
    J.affine_global_shadow (J.linearPart_exp R.L) R.lift_apply sh⟩

end Normalizing
end AffineDeck

namespace ProductCover.HasQuantitativePower

variable {M : Type} [MetricSpace M] [CompactSpace M] [PreconnectedSpace M]
    {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {p : X → M} {f : M ≃ₜ M} {F : X ≃ₜ X}
    (H : HasQuantitativePower f) (hb : SimplyConnectedBasis M)
    (hp : IsCoveringMap p) (ho : Surjective p) (hf : Semiconj p F f)
    (D : AffineDeck G (deck p)) (R : D.Normalizing) (J : GroupChart W G)
    (hk : D.Cocompact) (hyp : R.Hyperbolic J) (act : ∀ g x, F (g • x) = R.φ g • F x)

include H hb hp hf hk hyp act

theorem affine_on_cover :
    ∃ T : X ≃ₜ G, Semiconj T F R.lift ∧ ∀ (g : deck p) x, T (g • x) = D.act g (T x) := by
  let _ := D.metric J
  let _ := D.action
  have : IsIsometricSMul (deck p) G := D.metric_deck J
  have : ProperSpace G := D.metric_proper J
  obtain ⟨B⟩ := D.orbitNet J hk
  obtain ⟨ex,sh⟩ := R.global_dynamics J hyp
  exact H.conjugacy hb hp hf act B (U := R.lift) R.equivariant ex sh

include ho in
theorem affine_quotient :
    ∃ T : M ≃ₜ D.Space, Semiconj T f R.induced := by
  obtain ⟨T,hT,hg⟩ := H.affine_on_cover hb hp hf D R J hk hyp act
  have he (x y : X) : p x = p y ↔ D.proj (T x) = D.proj (T y) := by
    rw [D.proj_eq]
    constructor
    · intro h
      obtain ⟨g,hu⟩ := deck_transitive hp h
      exact ⟨g,by rw [← hg,hu]⟩
    · rintro ⟨g,h⟩
      rw [← hg] at h
      rw [← T.injective h,deck.proj_smul g]
  obtain ⟨t,ht⟩ := matching_quotients (hp.isQuotientMap ho)
    (D.quotient.comp T.isQuotientMap) he
  refine ⟨t,?_⟩
  intro a
  obtain ⟨x,rfl⟩ := ho a
  rw [← hf,ht,ht,comp_apply,comp_apply,hT]
  rfl

end ProductCover.HasQuantitativePower
end OneSided
