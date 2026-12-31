module

public import OneSided.ProductCoverOuter

/-!
# Based isomorphisms are realized by conjugacies

The exact isomorphism supplied at two chosen fixed points is induced
by the resulting conjugacy. We compare endpoints of lifted paths in
the two different covers.
-/

@[expose] public section
open Function Set
open scoped unitInterval
namespace OneSided.ProductCover

section
variable {M X N Y : Type*} [TopologicalSpace M] [TopologicalSpace X]
    [TopologicalSpace N] [TopologicalSpace Y]
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]
    {p : X → M} {q : Y → N} {f : M ≃ₜ N} {F : X ≃ₜ Y} {x : M} {y : N}
    {θ : deck p ≃* deck q}

theorem map_induced (hp : IsCoveringMap p) (ho : Surjective p)
    (hq : IsCoveringMap q) (ho' : Surjective q)
    (hf : ∀ u, q (F u) = f (p u)) (hx : f x = y) (e : p ⁻¹' {x}) (v : q ⁻¹' {y})
    (he : F e = v) (ht : ∀ a z, F (a • z) = θ a • F z) (a : FundamentalGroup M x) :
    basedDeck hq ho' v (FundamentalGroup.mapOfEq (⟨f,f.continuous⟩ : C(M,N)) hx a) =
      θ (basedDeck hp ho e a) := by
  let R := FundamentalGroup.mapOfEq (⟨f,f.continuous⟩ : C(M,N)) hx
  suffices ∀ γ : Path x x, basedDeck hq ho' v (R (.of (.mk γ))) =
      θ (basedDeck hp ho e (.of (.mk γ))) by
    change basedDeck hq ho' v (R (.of a.toPath)) =
      θ (basedDeck hp ho e (.of a.toPath))
    generalize a.toPath = b
    obtain ⟨γ⟩ := b
    exact this γ
  intro γ
  let Γ := hp.liftPath γ e (γ.source.trans e.2.symm)
  have hΓ : p ∘ Γ = γ := hp.liftPath_lifts ..
  have h₀ : Γ 0 = e := hp.liftPath_zero ..
  have h₁ : p (Γ 1) = p e := (congrFun hΓ 1).trans (γ.target.trans e.2.symm)
  obtain ⟨d,hd⟩ := deck_transitive hp h₁
  let L := deck_quotient hp ho
  have hγ : L.fundamentalGroupEquiv e (.of (.mk γ)) = .op d :=
    L.fundamentalGroupToMulOpposite_apply_mk_eq hΓ h₀ hd.symm
  let L' := deck_quotient hq ho'
  let δ : Path y y := (γ.map f.continuous).cast hx.symm hx.symm
  let Δ : C(I,Y) := ⟨F ∘ Γ,F.continuous.comp Γ.continuous⟩
  have hΔ : q ∘ Δ = δ := funext fun t => (hf _).trans (congrArg f (congrFun hΓ t))
  have h₀' : Δ 0 = v := (congrArg F h₀).trans he
  have h₁' : Δ 1 = θ d • v.val := by
    change F (Γ 1) = _
    rw [← hd,ht,he]
  have hδ : L'.fundamentalGroupEquiv v (.of (.mk δ)) = .op (θ d) :=
    L'.fundamentalGroupToMulOpposite_apply_mk_eq hΔ h₀' h₁'
  unfold R
  rw [FundamentalGroup.mapOfEq_apply]
  change (L'.fundamentalGroupEquiv v (.of (.mk δ))).unop⁻¹ =
    θ ((L.fundamentalGroupEquiv e (.of (.mk γ))).unop⁻¹)
  rw [hγ,hδ,map_inv]
  rfl

end

variable {M N : Type} [MetricSpace M] [CompactSpace M] [PreconnectedSpace M]
    [MetricSpace N] [CompactSpace N] [PreconnectedSpace N] {f : M ≃ₜ M} {g : N ≃ₜ N}

theorem HasQuantitativePower.realize_fundamental (H : HasQuantitativePower f)
    (K : HasQuantitativePower g) (hb : SimplyConnectedBasis M) (hb' : SimplyConnectedBasis N)
    {x : M} {y : N} (hx : f x = x) (hy : g y = y)
    (i : FundamentalGroup M x ≃* FundamentalGroup N y)
    (hi : Semiconj i (basedMap f hx) (basedMap g hy)) :
    ∃ (T : M ≃ₜ N) (hT : T x = y), Semiconj T f g ∧
      FundamentalGroup.mapOfEq (⟨T,T.continuous⟩ : C(M,N)) hT = i.toMonoidHom := by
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
  let j := A.symm.trans (i.trans B)
  have hj (a : deck p) (z : Y) : G (j a • z) = j (deckAut hF a) • G z := by
    obtain ⟨u,rfl⟩ := A.surjective a
    change G (B (i (A.symm (A u))) • z) = B (i (A.symm (deckAut hF (A u)))) • G z
    rw [A.symm_apply_apply,deckAut_apply hG,← hA u,A.symm_apply_apply,hi,← hB]
  obtain ⟨V,hV,hV'⟩ := H.match_lifts K hb hb' hp hq hF hG j (deckAut_apply hF) hj
  have h₀ : V e = v := (K.fixed_lift hb' hq hG).unique
    ((hV e).symm.trans (congrArg V hF')) hG'
  have rel (z w) : p z = p w ↔ q (V z) = q (V w) := by
    constructor
    · intro hh
      obtain ⟨a,rfl⟩ := deck_transitive hp hh
      rw [hV',deck.proj_smul (j a)]
    · intro hh
      obtain ⟨b,hh'⟩ := deck_transitive hq hh
      obtain ⟨a,rfl⟩ := j.surjective b
      rw [← hV'] at hh'
      rw [← V.injective hh',deck.proj_smul a]
  obtain ⟨T,hT⟩ := matching_quotients (hp.isQuotientMap ho)
    ((hq.isQuotientMap ho').comp V.isQuotientMap) rel
  have ht : T x = y := by rw [← he,hT,comp_apply,h₀,hv]
  refine ⟨T,ht,?_,?_⟩
  · intro u
    obtain ⟨z,rfl⟩ := ho u
    rw [← hF,hT,hT,comp_apply,comp_apply,hV,hG]
  apply MonoidHom.ext
  intro a
  apply B.injective
  have hu := map_induced hp ho hq ho' (F := V) (fun z => (hT z).symm)
    ht ⟨e,he⟩ ⟨v,hv⟩ h₀ hV' a
  exact hu.trans (congrArg (fun z => B (i z)) (A.symm_apply_apply a))

end OneSided.ProductCover
