module

public import OneSided.ProductCoverFundamental
public import OneSided.TorusDescent

/-!
# A complete invariant within the one-sided class

Matching the action of a lift on the deck group gives a conjugacy
between the two systems. The covers in the invariant are topological
and both metric constructions are supplied by the quantitative
criterion. No algebraic group realization enters the proof.
-/

@[expose] public section
open Function Set
namespace OneSided.ProductCover

variable {M N : Type} [MetricSpace M] [CompactSpace M] [PreconnectedSpace M]
    [MetricSpace N] [CompactSpace N] [PreconnectedSpace N] {f : M ≃ₜ M} {g : N ≃ₜ N}
    {X Y : Type*} [TopologicalSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    [TopologicalSpace Y] [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]
    {p : X → M} {q : Y → N} {F : X ≃ₜ X} {G : Y ≃ₜ Y}
    {θ : deck p ≃* deck p}

theorem HasQuantitativePower.match_lifts (H : HasQuantitativePower f)
    (K : HasQuantitativePower g) (hb : SimplyConnectedBasis M) (hb' : SimplyConnectedBasis N)
    (hp : IsCoveringMap p) (hq : IsCoveringMap q)
    (hf : Semiconj p F f) (hg : Semiconj q G g)
    (i : deck p ≃* deck q) (ht : ∀ a x, F (a • x) = θ a • F x)
    (hu : ∀ a y, G (i a • y) = i (θ a) • G y) :
    ∃ T : X ≃ₜ Y, Semiconj T F G ∧ ∀ a : deck p, ∀ x, T (a • x) = i a • T x := by
  obtain ⟨y⟩ := (inferInstance : Nonempty Y)
  obtain ⟨Z,d,r,ho,hr,hc,hl,hpr,_,hi,⟨B⟩,_,hw⟩ := K.shadow_cover hb' (q y)
  obtain ⟨V,hV⟩ := universal_change hq hr ho
  let j := i.trans (transportDeck V hV)
  let _ := MulAction.compHom Z j.toMonoidHom
  have : IsIsometricSMul (deck p) Z := OrbitNet.pull_isometric j
  obtain ⟨D⟩ := B.pull j
  have he (a : deck p) (u : Y) : a • V u = V (i a • u) := transport_apply V hV (i a) u
  let W := (V.symm.trans G).trans V
  have hv (u : Y) : W (V u) = V (G u) := by simp [W]
  have hW : Semiconj r W g := by
    intro z
    obtain ⟨u,rfl⟩ := V.surjective z
    rw [hv,hV,hg,hV]
  have heq (a : deck p) (z : Z) : W (a • z) = θ a • W z := by
    obtain ⟨u,rfl⟩ := V.surjective z
    rw [he,hv,hv,hu,he]
  obtain ⟨_,ex,sh⟩ := hw W hW
  obtain ⟨T,hT,hT'⟩ := H.conjugacy hb hp hf ht D heq ex sh
  refine ⟨T.trans V.symm,fun x => V.injective ?_,fun a x => V.injective ?_⟩
  · simp only [Homeomorph.trans_apply,V.apply_symm_apply,hT _,← hv]
  · simp only [Homeomorph.trans_apply,V.apply_symm_apply,hT' _,← he]

theorem HasQuantitativePower.match_bases (H : HasQuantitativePower f)
    (K : HasQuantitativePower g) (hb : SimplyConnectedBasis M) (hb' : SimplyConnectedBasis N)
    (hp : IsCoveringMap p) (hq : IsCoveringMap q) (hs : Surjective p) (hs' : Surjective q)
    (hf : Semiconj p F f) (hg : Semiconj q G g)
    (i : deck p ≃* deck q) (ht : ∀ a x, F (a • x) = θ a • F x)
    (hu : ∀ a y, G (i a • y) = i (θ a) • G y) :
    ∃ T : M ≃ₜ N, Semiconj T f g := by
  obtain ⟨V,hV,he⟩ := H.match_lifts K hb hb' hp hq hf hg i ht hu
  have rel (x y) : p x = p y ↔ q (V x) = q (V y) := by
    constructor
    · intro h
      obtain ⟨a,rfl⟩ := deck_transitive hp h
      rw [he,deck.proj_smul (i a)]
    · intro h
      obtain ⟨b,hb⟩ := deck_transitive hq h
      obtain ⟨a,rfl⟩ := i.surjective b
      rw [← he] at hb
      rw [← V.injective hb,deck.proj_smul a]
  obtain ⟨T,hT⟩ := matching_quotients (hp.isQuotientMap hs)
    ((hq.isQuotientMap hs').comp V.isQuotientMap) rel
  refine ⟨T,fun x => ?_⟩
  obtain ⟨u,rfl⟩ := hs x
  rw [← hf,hT,hT,comp_apply,comp_apply,hV,hg]


/-- Independent choices of universal coverings and lifts with
intertwined actions on the deck groups. -/
def SameDeckDynamics (f : M ≃ₜ M) (g : N ≃ₜ N) : Prop :=
  ∃ (X Y : Type) (_ : TopologicalSpace X) (_ : TopologicalSpace Y)
    (p : X → M) (q : Y → N) (F : X ≃ₜ X) (G : Y ≃ₜ Y)
    (θ : deck p ≃* deck p) (i : deck p ≃* deck q),
    SimplyConnectedSpace X ∧ LocallyPathConnectedSpace X ∧
      SimplyConnectedSpace Y ∧ LocallyPathConnectedSpace Y ∧
      IsCoveringMap p ∧ IsCoveringMap q ∧ Surjective p ∧ Surjective q ∧
      Semiconj p F f ∧ Semiconj q G g ∧
      (∀ a x, F (a • x) = θ a • F x) ∧ ∀ a y, G (i a • y) = i (θ a) • G y

theorem HasQuantitativePower.conjugacy_iff [Nonempty M]
    (H : HasQuantitativePower f) (K : HasQuantitativePower g)
    (hb : SimplyConnectedBasis M) (hb' : SimplyConnectedBasis N) :
    (∃ T : M ≃ₜ N, Semiconj T f g) ↔ SameDeckDynamics f g := by
  constructor
  · rintro ⟨T,hT⟩
    obtain ⟨x⟩ := (inferInstance : Nonempty M)
    obtain ⟨Z,_,r,ho,hr,hc,hl,_,_,_,_,⟨U,hU⟩,_⟩ := H.shadow_cover hb x
    let s := T ∘ r
    have eq : deck r = deck s := by
      ext a
      rw [deck.mem_iff,deck.mem_iff]
      exact ⟨fun h => funext fun z => congrArg T (congrFun h z),
        fun h => funext fun z => T.injective (congrFun h z)⟩
    refine ⟨Z,Z,inferInstance,inferInstance,r,s,U,U,deckAut hU,MulEquiv.subgroupCongr eq,
      hc,hl,hc,hl,hr,hr.homeomorph_comp T,ho,T.surjective.comp ho,
      hU,?_,deckAut_apply hU,?_⟩
    · intro z
      exact (congrArg T (hU z)).trans (hT (r z))
    exact deckAut_apply hU
  rintro ⟨X,Y,_,_,p,q,F,G,θ,i,_,_,_,_,hp,hq,hs,hs',hf,hg,ht,hu⟩
  exact H.match_bases K hb hb' hp hq hs hs' hf hg i ht hu

end OneSided.ProductCover
