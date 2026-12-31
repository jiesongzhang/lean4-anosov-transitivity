module

public import OneSided.ProductCoverClassification

/-!
# Classification using arbitrary fixed points

Changing the lift of a homeomorphism modifies the induced automorphism
by an inner automorphism. This removes any compatibility condition on
the chosen pair of fixed points in the fundamental group invariant.
-/

@[expose] public section
open Function Set
namespace OneSided.ProductCover

variable {M N : Type} [MetricSpace M] [CompactSpace M] [PreconnectedSpace M]
    [MetricSpace N] [CompactSpace N] [PreconnectedSpace N] {f : M ≃ₜ M} {g : N ≃ₜ N}
    {x : M} {y : N}

/-- Intertwining up to a single inner automorphism. -/
def SameOuterDynamics (hx : f x = x) (hy : g y = y) : Prop :=
  ∃ (i : FundamentalGroup M x ≃* FundamentalGroup N y) (b : FundamentalGroup N y),
    ∀ a, basedMap g hy (i a) = b * i (basedMap f hx a) * b⁻¹

theorem HasQuantitativePower.match_outer (H : HasQuantitativePower f)
    (K : HasQuantitativePower g) (hb : SimplyConnectedBasis M) (hb' : SimplyConnectedBasis N)
    (hx : f x = x) (hy : g y = y)
    (h : SameOuterDynamics hx hy) : ∃ T : M ≃ₜ N, Semiconj T f g := by
  obtain ⟨i,b,hi⟩ := h
  obtain ⟨X,_,p,ho,hp,hc,hl,_⟩ := H.shadow_cover hb x
  obtain ⟨Y,_,q,ho',hq,hc',hl',_⟩ := K.shadow_cover hb' y
  obtain ⟨e,he⟩ := ho x
  obtain ⟨v,hv⟩ := ho' y
  obtain ⟨F,hF,hF'⟩ := lift_homeo hp f (show p e = f (p e) by rw [he,hx])
  obtain ⟨G,hG,hG'⟩ := lift_homeo hq g (show q v = g (q v) by rw [hv,hy])
  let A := basedDeck hp ho (x := x) ⟨e,he⟩
  let B := basedDeck hq ho' (x := y) ⟨v,hv⟩
  have hA : Semiconj A (basedMap f hx) (deckAut hF) :=
    basedDeck_natural hp ho hF hx ⟨e,he⟩ hF' (deckAut_apply hF)
  have hB : Semiconj B (basedMap g hy) (deckAut hG) :=
    basedDeck_natural hq ho' hG hy ⟨v,hv⟩ hG' (deckAut_apply hG)
  let W := G.trans ((B b)⁻¹).val
  have hw : Semiconj q W g := fun z => (deck.proj_smul (B b)⁻¹ (G z)).trans (hG z)
  refine H.match_bases K hb hb' hp hq ho ho' hF hw (A.symm.trans (i.trans B))
    (deckAut_apply hF) (fun a z => ?_)
  obtain ⟨u,rfl⟩ := A.surjective a
  change (B b)⁻¹ • G (B (i (A.symm (A u))) • z) =
    B (i (A.symm (deckAut hF (A u)))) • (B b)⁻¹ • G z
  rw [A.symm_apply_apply,deckAut_apply hG,← hA u,A.symm_apply_apply,← hB,hi,
    map_mul,map_mul,map_inv,mul_smul,mul_smul,inv_smul_smul]

omit [CompactSpace N] [PreconnectedSpace N] in
theorem HasQuantitativePower.outer_of_conjugacy (H : HasQuantitativePower f)
    (hb : SimplyConnectedBasis M) (hx : f x = x) (hy : g y = y)
    {T : M ≃ₜ N} (hT : Semiconj T f g) : SameOuterDynamics hx hy := by
  obtain ⟨X,_,p,ho,hp,hc,hl,_⟩ := H.shadow_cover hb x
  let q := T ∘ p
  have hq : IsCoveringMap q := hp.homeomorph_comp T
  have ho' : Surjective q := T.surjective.comp ho
  obtain ⟨e,he⟩ := ho x
  obtain ⟨v,hv⟩ := ho' y
  obtain ⟨F,hF,hF'⟩ := lift_homeo hp f (show p e = f (p e) by rw [he,hx])
  obtain ⟨G,hG,hG'⟩ := lift_homeo hq g (show q v = g (q v) by rw [hv,hy])
  have eq : deck p = deck q := by
    ext a
    rw [deck.mem_iff,deck.mem_iff]
    exact ⟨fun h => funext fun z => congrArg T (congrFun h z),
      fun h => funext fun z => T.injective (congrFun h z)⟩
  let j := MulEquiv.subgroupCongr eq
  have hqF : Semiconj q F g := fun z => (congrArg T (hF z)).trans (hT (p z))
  let d : deck q := ⟨F.symm.trans G,by
    rw [deck.mem_iff]
    ext z
    change q (G (F.symm z)) = q z
    rw [hG,← hqF,F.apply_symm_apply]⟩
  have hd (z : X) : G z = d • F z := congrArg G (F.symm_apply_apply z).symm
  have hj (a : deck p) : deckAut hG (j a) = d * j (deckAut hF a) * d⁻¹ := by
    apply deck_injective hq (G e)
    change deckAut hG (j a) • G e = _ • G e
    rw [← deckAut_apply hG,hd,hd,mul_smul,mul_smul,inv_smul_smul]
    exact congrArg (fun z => d • z) (deckAut_apply hF a e)
  let A := basedDeck hp ho (x := x) ⟨e,he⟩
  let B := basedDeck hq ho' (x := y) ⟨v,hv⟩
  have hA : Semiconj A (basedMap f hx) (deckAut hF) :=
    basedDeck_natural hp ho hF hx ⟨e,he⟩ hF' (deckAut_apply hF)
  have hB : Semiconj B (basedMap g hy) (deckAut hG) :=
    basedDeck_natural hq ho' hG hy ⟨v,hv⟩ hG' (deckAut_apply hG)
  refine ⟨A.trans (j.trans B.symm),B.symm d,fun a => B.injective ?_⟩
  simp only [MulEquiv.trans_apply,map_mul,map_inv,B.apply_symm_apply,hA _,hB _,hj]

theorem HasQuantitativePower.outer_iff (H : HasQuantitativePower f)
    (K : HasQuantitativePower g) (hb : SimplyConnectedBasis M) (hb' : SimplyConnectedBasis N)
    (hx : f x = x) (hy : g y = y) :
    (∃ T : M ≃ₜ N, Semiconj T f g) ↔ SameOuterDynamics hx hy :=
  ⟨fun ⟨_,hT⟩ => H.outer_of_conjugacy hb hx hy hT,H.match_outer K hb hb' hx hy⟩

end OneSided.ProductCover
