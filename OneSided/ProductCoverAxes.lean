module

public import OneSided.ProductCoverIntrinsic
public import OneSided.HausdorffDisks
public import Mathlib.Topology.Covering.Deck

/-!
# The two coordinate foliations and their dynamics

Uniqueness of lifts makes intrinsic leaf sections equivariant. Thus
the lifted dynamics preserves the bracket and contracts its appropriate
intrinsic side.
-/

@[expose] public section

open Function Filter Set Metric Topology
namespace OneSided.ProductCover

variable {M X : Type} [MetricSpace M] [CompactSpace M] [MetricSpace X]
  {g : M ≃ₜ M} {A : PathAtlas g} {U : PathAtlas g.symm}

structure LeafSection (A : PathAtlas g) (p : X → M) (e : X) (s : Set X) where
  lift : OrbitLeaf A (p e) → X
  continuous : Continuous lift
  point : ∀ z, p (lift z) = z.pt
  center : lift (OrbitLeaf.center A (p e)) = e
  onto : range lift = s

theorem LeafSection.invariant {p : X → M} {L : X → Set X}
    (S : ∀ e, LeafSection A p e (L e)) (hc : IsCoveringMap p)
    (F : X ≃ₜ X) (hF : Semiconj p F g) (e w : X) :
    F w ∈ L (F e) ↔ w ∈ L e := by
  let _ := leafPathConnected A (p e)
  let T := (OrbitLeaf.iterate A (p e) 1).trans (OrbitLeaf.relabel A
    (show g^[1] (p e) = p (F e) from (hF e).symm)).toHomeomorph
  have ht (z) : (T z).pt = g z.pt := by
    simp only [T,Homeomorph.trans_apply,IsometryEquiv.coe_toHomeomorph,
      OrbitLeaf.relabel_pt,OrbitLeaf.iterate_pt,iterate_one]
  have he : T (OrbitLeaf.center A (p e)) = OrbitLeaf.center A (p (F e)) :=
    OrbitLeaf.ext ((ht _).trans (hF e).symm)
  have H : F ∘ (S e).lift = (S (F e)).lift ∘ T := by
    apply hc.eq_of_comp_eq (F.continuous.comp (S e).continuous)
      ((S (F e)).continuous.comp T.continuous) _ (OrbitLeaf.center A (p e))
    · rw [comp_apply,comp_apply,(S e).center,he,(S (F e)).center]
    ext z
    simp only [comp_apply,hF _,(S e).point,(S (F e)).point,ht]
  rw [← (S e).onto,← (S (F e)).onto]
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨z,rfl⟩ := T.surjective u
    exact ⟨z,F.injective ((congrFun H z).trans hu)⟩
  · rintro ⟨z,rfl⟩
    exact ⟨T z,(congrFun H z).symm⟩

omit [CompactSpace M] in
theorem inverse_semiconj {p : X → M} {F : X ≃ₜ X} (hF : Semiconj p F g) :
    Semiconj p F.symm g.symm := by
  intro e
  apply g.injective
  rw [← hF,F.apply_symm_apply,g.apply_symm_apply]

namespace Total

variable {h : Continuation A U} {hs : Dynamics.HasTwoSidedShadowing g} {x : M}

noncomputable def stableSection (e : Total h hs x) : LeafSection A proj e e.stable := by
  let F := h.horizontal e.plane.2
  let T := OrbitLeaf.rebase A (F e.plane.1).stable
  let i (z : OrbitLeaf A e.proj) : Total h hs x := mk (F.symm (T z),e.plane.2)
  refine ⟨i,(coords h hs x).symm.continuous.comp
    ((F.symm.continuous.comp T.continuous).prodMk continuous_const),?_,?_,?_⟩
  · intro z
    change (F (F.symm (T z))).pt = _
    rw [F.apply_symm_apply]
    rfl
  · change mk (F.symm (F e.plane.1),e.plane.2) = _
    rw [F.symm_apply_apply]
  ext w
  constructor
  · rintro ⟨z,rfl⟩
    rfl
  intro hw
  refine ⟨T.symm (F w.plane.1),?_⟩
  change w.plane.2 = e.plane.2 at hw
  unfold i
  rw [T.apply_symm_apply,F.symm_apply_apply,← hw]

noncomputable def unstableSection (e : Total h hs x) : LeafSection U proj e e.unstable := by
  let B := (LocalRectangle.exists_small A U hs zero_lt_one).choose
  let F := h.upright B e.plane.1
  let T := OrbitLeaf.rebase U (F e.plane.2).stable
  let i (z : OrbitLeaf U e.proj) : Total h hs x := mk (e.plane.1,F.symm (T z))
  refine ⟨i,(coords h hs x).symm.continuous.comp
    (continuous_const.prodMk (F.symm.continuous.comp T.continuous)),?_,?_,?_⟩
  · intro z
    change (F (F.symm (T z))).pt = _
    rw [F.apply_symm_apply]
    rfl
  · change mk (e.plane.1,F.symm (F e.plane.2)) = _
    rw [F.symm_apply_apply]
  ext w
  constructor
  · rintro ⟨z,rfl⟩
    rfl
  intro hw
  refine ⟨T.symm (F w.plane.2),?_⟩
  change w.plane.1 = e.plane.1 at hw
  unfold i
  rw [T.apply_symm_apply,F.symm_apply_apply,← hw]

theorem preserves_isometry (D : Total h hs x ≃ₜ Total h hs x)
    (hp : ∀ e, (D e).proj = e.proj) : Isometry D := by
  have step (T : Total h hs x ≃ₜ Total h hs x) (ht : ∀ e, (T e).proj = e.proj)
      (e w : Total h hs x) : dist (T e) (T w) ≤ dist e w := by
    rw [dist_eq,dist_eq]
    apply le_csInf (h.finite hs x e.plane w.plane)
    rintro R ⟨hr,γ,hγ,h₀,h₁,speed⟩
    apply LiftCost.upper
    let c := (coords h hs x) ∘ T ∘ (coords h hs x).symm ∘ γ
    refine ⟨hr,c,(coords h hs x).continuous.comp (T.continuous.comp
      ((coords h hs x).symm.continuous.comp hγ)),?_,?_,?_⟩
    · simp only [c,comp_apply,h₀]; rfl
    · simp only [c,comp_apply,h₁]; rfl
    intro a b
    change dist (T (mk (γ a))).proj (T (mk (γ b))).proj ≤ _
    rw [ht,ht]
    exact speed a b
  apply Isometry.of_dist_eq
  intro e w
  have h' (v) : (D.symm v).proj = v.proj :=
    (hp _).symm.trans (congrArg proj (D.apply_symm_apply v))
  exact le_antisymm (step D hp e w) (by simpa only [D.symm_apply_apply] using step D.symm h' (D e) (D w))

theorem deck_isometry (D : deck (proj : Total h hs x → M)) :
    Isometry (fun e : Total h hs x => D • e) :=
  preserves_isometry D.val (fun e => deck.proj_smul D e)

end Total
end OneSided.ProductCover
