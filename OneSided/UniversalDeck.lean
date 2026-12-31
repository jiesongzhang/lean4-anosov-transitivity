module

public import Mathlib.Topology.Covering.Deck
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Algebra.Group.Equiv.Opposite

/-!
# The deck group of a simply connected covering

We use the actual group of homeomorphisms over p. Lifting p, with a
prescribed value in a fiber, gives transitivity. Uniqueness gives both
inverses and freeness. Inversion corrects the opposite group convention
in the monodromy isomorphism.
-/

@[expose] public section
open Function Topology
namespace OneSided.ProductCover
variable {E M : Type*} [TopologicalSpace E] [TopologicalSpace M]
    {p : E → M} (hp : IsCoveringMap p)

include hp
theorem deck_injective [PreconnectedSpace E] (x : E) :
    Injective fun u : deck p => u • x := by
  intro u v h
  apply Subtype.ext
  apply Homeomorph.ext
  exact congrFun (hp.eq_of_comp_eq u.val.continuous v.val.continuous
    (u.property.trans v.property.symm) x h)

variable [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]

theorem deck_transitive {x y : E} (h : p x = p y) : ∃ u : deck p, u • y = x := by
  let P : C(E,M) := ⟨p,hp.continuous⟩
  obtain ⟨a,⟨ha,hap⟩,-⟩ := hp.existsUnique_continuousMap_lifts P y x h
  obtain ⟨b,⟨hb,hbp⟩,-⟩ := hp.existsUnique_continuousMap_lifts P x y h.symm
  change p ∘ a = p at hap
  change p ∘ b = p at hbp
  have hl : b ∘ a = id := hp.eq_of_comp_eq (b.continuous.comp a.continuous) continuous_id
    (by rw [← comp_assoc,hbp,hap,comp_id]) y (by rw [comp_apply,ha,hb,id_eq])
  have hr : a ∘ b = id := hp.eq_of_comp_eq (a.continuous.comp b.continuous) continuous_id
    (by rw [← comp_assoc,hap,hbp,comp_id]) x (by rw [comp_apply,hb,ha,id_eq])
  let u : E ≃ₜ E := ⟨⟨a,b,congrFun hl,congrFun hr⟩,a.continuous,b.continuous⟩
  exact ⟨⟨u,hap⟩,ha⟩

theorem deck_quotient (hs : Surjective p) : IsQuotientCoveringMap p (deck p) := by
  refine (isQuotientCoveringMap_iff_isCoveringMap_and ..).mpr
    ⟨hp,hs,inferInstance,⟨fun g g' e => deck_injective hp e (a₁ := g) (a₂ := g')⟩,?_⟩
  intro x y
  exact ⟨fun h => deck_transitive hp h,fun ⟨g,hg⟩ => hg ▸ deck.proj_smul g y⟩

noncomputable def fundamental_deck (hp : IsCoveringMap p) (hs : Surjective p) (x : M) :
    FundamentalGroup M x ≃* deck p :=
  ((deck_quotient hp hs).fundamentalGroupEquiv (x := x)
    ⟨(hs x).choose,(hs x).choose_spec⟩).trans (MulEquiv.inv' _).symm

end OneSided.ProductCover
