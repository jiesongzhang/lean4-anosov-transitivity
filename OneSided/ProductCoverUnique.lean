module

public import OneSided.ProductCoverRealize

/-!
# Uniqueness in the based classification

Two lifts realizing the same homomorphism on deck groups stay within
bounded distance on a compact set of orbit representatives, hence on
the entire covering space. Bounded expansiveness then identifies them.
-/

@[expose] public section
open Function Set Metric
namespace OneSided.ProductCover

section
variable {M N X Y : Type*}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace X] [TopologicalSpace Y]
    [SimplyConnectedSpace X] [SimplyConnectedSpace Y]
    [LocallyPathConnectedSpace X] [LocallyPathConnectedSpace Y]
    {p : X → M} {q : Y → N} {f : M ≃ₜ M} {g : N ≃ₜ N}
    {F : X ≃ₜ X} {G : Y ≃ₜ Y} {x : M} {y : N}

theorem lift_pointed (hp : IsCoveringMap p) (ho : Surjective p)
    (hq : IsCoveringMap q) (ho' : Surjective q)
    (hf : Semiconj p F f) (hg : Semiconj q G g)
    (e : p ⁻¹' {x}) (v : q ⁻¹' {y}) (he : F e = e) (hv : G v = v)
    {T : M ≃ₜ N} (hT : T x = y) (h : Semiconj T f g)
    {i : FundamentalGroup M x ≃* FundamentalGroup N y}
    (hi : FundamentalGroup.mapOfEq (⟨T,T.continuous⟩ : C(M,N)) hT = i.toMonoidHom) :
    ∃ V : X ≃ₜ Y, (∀ z, q (V z) = T (p z)) ∧ Semiconj V F G ∧
      ∀ (a : FundamentalGroup M x) (z : X),
        V (basedDeck hp ho e a • z) = basedDeck hq ho' v (i a) • V z := by
  obtain ⟨U,hU⟩ := universal_change (hp.homeomorph_comp T) hq ho'
  have hs : q v = q (U e) := by
    rw [hU,comp_apply,show p e = x from e.2,hT]
    exact v.2
  obtain ⟨d,hd⟩ := deck_transitive hq hs
  let V := U.trans d.val
  have hV (z) : q (V z) = T (p z) := (deck.proj_smul d _).trans (hU z)
  have h₀ : V e = v := hd
  refine ⟨V,hV,?_,?_⟩
  · have heq : V ∘ F = G ∘ V := by
      apply hq.eq_of_comp_eq (V.continuous.comp F.continuous) (G.continuous.comp V.continuous)
        _ e.val
      · rw [comp_apply,comp_apply,he,h₀,hv]
      ext z
      simp only [comp_apply,hV,hf _,hg _,h _]
    exact congrFun heq
  have eq : deck p = deck (T ∘ p) := by
    ext a
    rw [deck.mem_iff,deck.mem_iff]
    exact ⟨fun j => funext fun z => congrArg T (congrFun j z),
      fun j => funext fun z => T.injective (congrFun j z)⟩
  let j := (MulEquiv.subgroupCongr eq).trans (transportDeck V (p := T ∘ p) hV)
  have hj (a : deck p) (z : X) : V (a • z) = j a • V z :=
    (transport_apply V (p := T ∘ p) hV (MulEquiv.subgroupCongr eq a) z).symm
  intro a z
  have hh := map_induced hp ho hq ho' hV hT e v h₀ hj a
  rw [hi] at hh
  rw [hj,← hh]
  rfl

end

variable {M N : Type} [MetricSpace M] [CompactSpace M] [PreconnectedSpace M]
    [MetricSpace N] [CompactSpace N] [PreconnectedSpace N] {f : M ≃ₜ M} {g : N ≃ₜ N}

theorem HasQuantitativePower.realize_unique (H : HasQuantitativePower f)
    (K : HasQuantitativePower g) (hb : SimplyConnectedBasis M) (hb' : SimplyConnectedBasis N)
    {x : M} {y : N} (hx : f x = x) (hy : g y = y)
    (i : FundamentalGroup M x ≃* FundamentalGroup N y)
    (hi : Semiconj i (basedMap f hx) (basedMap g hy)) :
    ∃! T : M ≃ₜ N, ∃ hT : T x = y, Semiconj T f g ∧
      FundamentalGroup.mapOfEq (⟨T,T.continuous⟩ : C(M,N)) hT = i.toMonoidHom := by
  obtain ⟨T,hT,h,ht⟩ := H.realize_fundamental K hb hb' hx hy i hi
  refine ⟨T,⟨hT,h,ht⟩,?_⟩
  rintro S ⟨hS,k,hs⟩
  obtain ⟨X,_,p,ho,hp,hc,hl,hpr,_,hi',⟨A⟩,_⟩ := H.shadow_cover hb x
  obtain ⟨Y,_,q,ho',hq,hc',hl',_,_,hj,_,_,hd⟩ := K.shadow_cover hb' y
  obtain ⟨e,he⟩ := ho x
  obtain ⟨v,hv⟩ := ho' y
  obtain ⟨F,hF,hF'⟩ := lift_homeo hp f (show p e = f (p e) by rw [he,hx])
  obtain ⟨G,hG,hG'⟩ := lift_homeo hq g (show q v = g (q v) by rw [hv,hy])
  obtain ⟨V,hV,hV',hv'⟩ := lift_pointed hp ho hq ho' hF hG (x := x) (y := y)
    ⟨e,he⟩ ⟨v,hv⟩ hF' hG' hT h ht
  obtain ⟨W,hW,hW',hw'⟩ := lift_pointed hp ho hq ho' hF hG (x := x) (y := y)
    ⟨e,he⟩ ⟨v,hv⟩ hF' hG' hS k hs
  obtain ⟨R,hR⟩ := A.dense
  obtain ⟨C,hC⟩ := (isCompact_closedBall A.o R).bddAbove_image
    (W.continuous.dist V.continuous).continuousOn
  have bound (z) : dist (W z) (V z) ≤ C := by
    obtain ⟨d,hd⟩ := hR z
    have hn : d⁻¹ • z ∈ closedBall A.o R := by
      rw [mem_closedBall,← dist_smul d,smul_inv_smul]
      exact hd
    have hu : dist (W (d⁻¹ • z)) (V (d⁻¹ • z)) ≤ C := hC (mem_image_of_mem _ hn)
    obtain ⟨a,ha⟩ := (basedDeck hp ho (x := x) ⟨e,he⟩).surjective d⁻¹
    rwa [← ha,hw',hv',dist_smul] at hu
  ext u
  obtain ⟨z,rfl⟩ := ho u
  rw [← hV,← hW]
  apply congrArg q
  refine (hd G hG).2.1 _ _ ⟨C,fun n => ?_⟩
  rw [← matched_iterates hW',← matched_iterates hV']
  exact bound _

end OneSided.ProductCover
