module

public import OneSided.DeckRigidity
public import OneSided.AffineCover

/-!
# A second construction of the affine model

Orbit matching only uses the translation lattice. The other deck
transformations are then seen to be affine by the compact oscillation
argument. No construction of offsets by averaging is required here.
-/

@[expose] public section
open Function
namespace OneSided
open ProductCover

variable {G W M X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group.IsNilpotent G] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [TopologicalSpace M] [MetricSpace X] [ProperSpace X] [LocallyPathConnectedSpace X]
    [SimplyConnectedSpace X] {p : X → M} [IsIsometricSMul (_root_.deck p) X]
    {N : Subgroup (_root_.deck p)} [N.Normal] [N.FiniteIndex]
    {f : M ≃ₜ M} {F : X ≃ₜ X} (hp : IsCoveringMap p) (ho : Surjective p)
    (hf : Semiconj p F f) (θ : _root_.deck p ≃* _root_.deck p)
    (hn : ∀ g, θ g ∈ N ↔ g ∈ N) (ht : ∀ g x, F (g • x) = θ g • F x)

include hp ho hf hn ht
theorem MalcevLattice.dynamic_realization (D : MalcevLattice N G)
    (J : LogCoordinates.GroupChart W G) (A : OrbitNet (_root_.deck p) X)
    (prod : BoundedProduct F) (sh : GlobalShadow F) :
    ∃ B : AffineCover f G (_root_.deck p), B.L = D.prolong θ hn := by
  obtain ⟨hex,T,hT,tr⟩ := D.match_translation J A prod sh (MalcevLattice.restrict θ hn)
    (fun g x => ht g.val x)
  obtain ⟨a,ha,hg⟩ := D.affine_deck T tr θ hn hT ht hex
  refine ⟨⟨p ∘ T.symm,hp.comp_homeomorph T.symm,ho.comp T.symm.surjective,a,
    D.linear a,?_,?_,?_,D.finite_linear ha,D.prolong θ hn,?_⟩,rfl⟩
  · intro g k y
    obtain ⟨x,rfl⟩ := T.surjective y
    rw [← hg,← hg,← hg,mul_smul]
  · intro g e
    apply deck_injective hp A.o
    apply T.injective
    change T (g • A.o) = T ((1 : _root_.deck p) • A.o)
    rw [hg,e,one_smul]
  · intro x y
    obtain ⟨u,rfl⟩ := T.surjective x
    obtain ⟨v,rfl⟩ := T.surjective y
    simp only [comp_apply,T.symm_apply_apply,← hg,T.injective.eq_iff]
    exact ⟨deck_transitive hp,fun ⟨g,h⟩ => h ▸ deck.proj_smul g v⟩
  · intro x
    obtain ⟨u,rfl⟩ := T.surjective x
    change p (T.symm (D.extend _ (T u))) = f (p (T.symm (T u)))
    rw [← hT,T.symm_apply_apply,T.symm_apply_apply,hf]

end OneSided
