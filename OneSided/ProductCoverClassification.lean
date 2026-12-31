module

public import OneSided.ProductCoverMonodromy

/-!
# Topological classification by the induced homomorphism on π₁

For two homeomorphisms satisfying the quantitative criterion, it is
necessary and sufficient to identify their fundamental groups at some
fixed points so that the induced homomorphisms agree. Neither a map
between the spaces nor any universal-cover data are required in the
algebraic invariant.
-/

@[expose] public section
open Function Set
namespace OneSided.ProductCover

variable {M N : Type} [MetricSpace M] [CompactSpace M] [PreconnectedSpace M]
    [MetricSpace N] [CompactSpace N] [PreconnectedSpace N] {f : M ≃ₜ M} {g : N ≃ₜ N}

/-- Agreement of the induced maps at a pair of fixed points. -/
def SameFundamentalDynamics (f : M ≃ₜ M) (g : N ≃ₜ N) : Prop :=
  ∃ (x : M) (y : N) (hx : f x = x) (hy : g y = y)
    (i : FundamentalGroup M x ≃* FundamentalGroup N y),
    Semiconj i (basedMap f hx) (basedMap g hy)

theorem HasQuantitativePower.match_fundamental (H : HasQuantitativePower f)
    (K : HasQuantitativePower g) (hb : SimplyConnectedBasis M) (hb' : SimplyConnectedBasis N)
    (h : SameFundamentalDynamics f g) : ∃ T : M ≃ₜ N, Semiconj T f g := by
  obtain ⟨x,y,hx,hy,i,hi⟩ := h
  obtain ⟨X,_,p,ho,hp,hc,hl,_⟩ := H.shadow_cover hb x
  obtain ⟨Y,_,q,ho',hq,hc',hl',_⟩ := K.shadow_cover hb' y
  obtain ⟨e,he⟩ := ho x
  obtain ⟨v,hv⟩ := ho' y
  obtain ⟨F,hF,hF'⟩ := lift_homeo hp f (show p e = f (p e) by rw [he,hx])
  obtain ⟨G,hG,hG'⟩ := lift_homeo hq g (show q v = g (q v) by rw [hv,hy])
  let A := basedDeck hp ho (x := x) ⟨e,he⟩
  let B := basedDeck hq ho' (x := y) ⟨v,hv⟩
  have hA := basedDeck_natural hp ho hF hx ⟨e,he⟩ hF' (deckAut_apply hF)
  have hB := basedDeck_natural hq ho' hG hy ⟨v,hv⟩ hG' (deckAut_apply hG)
  refine H.match_bases K hb hb' hp hq ho ho' hF hG (A.symm.trans (i.trans B))
    (deckAut_apply hF) (fun a z => ?_)
  obtain ⟨u,rfl⟩ := A.surjective a
  change G (B (i (A.symm (A u))) • z) = B (i (A.symm (deckAut hF (A u)))) • G z
  rw [A.symm_apply_apply,deckAut_apply hG,← hA u,A.symm_apply_apply,hi,← hB]

theorem HasQuantitativePower.fixed_lift (H : HasQuantitativePower f)
    (hb : SimplyConnectedBasis M) {X : Type*} [TopologicalSpace X]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {p : X → M} {F : X ≃ₜ X} (hp : IsCoveringMap p) (hf : Semiconj p F f) :
    ∃! e, F e = e :=
  H.fixed_power hb hp (k := 1) zero_lt_one hf

theorem HasQuantitativePower.fundamental_of_deck (H : HasQuantitativePower f)
    (K : HasQuantitativePower g) (hb : SimplyConnectedBasis M) (hb' : SimplyConnectedBasis N)
    (h : SameDeckDynamics f g) : SameFundamentalDynamics f g := by
  obtain ⟨X,Y,_,_,p,q,F,G,θ,i,_,_,_,_,hp,hq,ho,ho',hF,hG,ht,hu⟩ := h
  obtain ⟨e,he,-⟩ := H.fixed_lift hb hp hF
  obtain ⟨v,hv,-⟩ := K.fixed_lift hb' hq hG
  have hx : f (p e) = p e := (hF e).symm.trans (congrArg p he)
  have hy : g (q v) = q v := (hG v).symm.trans (congrArg q hv)
  let A := basedDeck hp ho (x := p e) ⟨e,rfl⟩
  let B := basedDeck hq ho' (x := q v) ⟨v,rfl⟩
  let φ := i.symm.trans (θ.trans i)
  have hu' (a : deck q) (y : Y) : G (a • y) = φ a • G y := by
    obtain ⟨b,rfl⟩ := i.surjective a
    simp only [φ,MulEquiv.trans_apply,i.symm_apply_apply,hu]
  have hA : Semiconj A (basedMap f hx) θ := basedDeck_natural hp ho hF hx _ he ht
  have hB : Semiconj B (basedMap g hy) φ := basedDeck_natural hq ho' hG hy _ hv hu'
  refine ⟨p e,q v,hx,hy,A.trans (i.trans B.symm),fun u => B.injective ?_⟩
  change B (B.symm (i (A (basedMap f hx u)))) = B (basedMap g hy (B.symm (i (A u))))
  rw [B.apply_symm_apply,hA,hB,B.apply_symm_apply]
  simp only [φ,MulEquiv.trans_apply,i.symm_apply_apply]

theorem HasQuantitativePower.fundamental_iff [Nonempty M]
    (H : HasQuantitativePower f) (K : HasQuantitativePower g)
    (hb : SimplyConnectedBasis M) (hb' : SimplyConnectedBasis N) :
    (∃ T : M ≃ₜ N, Semiconj T f g) ↔ SameFundamentalDynamics f g :=
  ⟨fun h => H.fundamental_of_deck K hb hb' ((H.conjugacy_iff K hb hb').mp h),
    H.match_fundamental K hb hb'⟩

end OneSided.ProductCover
