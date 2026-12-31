module

public import OneSided.ProductCoverDynamics
public import OneSided.ProductCoverAnosov
public import OneSided.LiftNeighborhoods
public import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# The deck action on the metric product cover

A homeomorphism lifts to a homeomorphism by lifting its two directions
with matched basepoints. Conjugation gives the induced automorphism of
the entire deck group. Properness, compactness downstairs and the
isometric deck action give a discrete, coarsely dense orbit.
-/

@[expose] public section

open Function Set Metric Topology
namespace OneSided.ProductCover

section General

variable {M E : Type*} [MetricSpace M] [MetricSpace E] {p : E → M} {f : M ≃ₜ M}
  {F : E ≃ₜ E}

theorem conjugate_mem (hf : Semiconj p F f) (a : deck p) :
    F * a.val * F⁻¹ ∈ deck p := by
  rw [deck.mem_iff]
  ext e
  change p (F (a • F.symm e)) = p e
  rw [hf,deck.proj_smul a,← hf,F.apply_symm_apply]

noncomputable def deckAut (hf : Semiconj p F f) : deck p ≃* deck p where
  toFun a := ⟨F * a.val * F⁻¹,conjugate_mem hf a⟩
  invFun a := ⟨F⁻¹ * a.val * F,by
    have hh : Semiconj p F.symm f.symm := by
      intro e
      apply f.injective
      rw [← hf,F.apply_symm_apply,f.apply_symm_apply]
    exact conjugate_mem hh a⟩
  left_inv a := by apply Subtype.ext; change F⁻¹ * (F * a.val * F⁻¹) * F = a.val; group
  right_inv a := by apply Subtype.ext; change F * (F⁻¹ * a.val * F) * F⁻¹ = a.val; group
  map_mul' a b := by
    apply Subtype.ext
    change F * (a.val*b.val) * F⁻¹ = (F*a.val*F⁻¹) * (F*b.val*F⁻¹)
    group

theorem deckAut_apply (hf : Semiconj p F f) (a : deck p) (e : E) :
    F (a • e) = deckAut hf a • F e := by
  change F (a • e) = F (a • F.symm (F e))
  rw [F.symm_apply_apply]

variable [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]

theorem lift_homeo (hp : IsCoveringMap p) (f : M ≃ₜ M) {x y : E} (he : p y = f (p x)) :
    ∃ F : E ≃ₜ E, Semiconj p F f ∧ F x = y := by
  let P : C(E,M) := ⟨f ∘ p,f.continuous.comp hp.continuous⟩
  let Q : C(E,M) := ⟨f.symm ∘ p,f.symm.continuous.comp hp.continuous⟩
  have he' : p x = f.symm (p y) := by rw [he,f.symm_apply_apply]
  obtain ⟨a,⟨ha,hap⟩,-⟩ := hp.existsUnique_continuousMap_lifts P x y he
  obtain ⟨b,⟨hb,hbp⟩,-⟩ := hp.existsUnique_continuousMap_lifts Q y x he'
  have ha' : Semiconj p a f := congrFun hap
  have hb' : Semiconj p b f.symm := congrFun hbp
  have hl : b ∘ a = id := hp.eq_of_comp_eq (b.continuous.comp a.continuous) continuous_id
    (by ext e; simp only [comp_apply,hb' _,ha' _,f.symm_apply_apply,id_eq]) x
    (by rw [comp_apply,ha,hb,id_eq])
  have hr : a ∘ b = id := hp.eq_of_comp_eq (a.continuous.comp b.continuous) continuous_id
    (by ext e; simp only [comp_apply,hb' _,ha' _,f.apply_symm_apply,id_eq]) y
    (by rw [comp_apply,hb,ha,id_eq])
  exact ⟨⟨⟨a,b,congrFun hl,congrFun hr⟩,a.continuous,b.continuous⟩,ha',ha⟩

theorem orbitNet [ProperSpace E] [CompactSpace M] [IsIsometricSMul (deck p) E]
    (hp : IsCoveringMap p) (hs : Surjective p) (o : E) : Nonempty (OrbitNet (deck p) E) := by
  refine ⟨⟨o,?_,?_⟩⟩
  · intro R
    have hf : IsDiscrete (p ⁻¹' {p o}) :=
      isDiscrete_iff_discreteTopology.mpr (hp (p o)).discreteTopology_fiber
    have hc := (isCompact_closedBall o R).inter_right
      (isClosed_singleton.preimage hp.continuous (t := {p o}))
    have hfin := hc.finite (hf.mono inter_subset_right)
    exact (hfin.preimage (deck_injective hp o).injOn).subset
      (fun a ha => ⟨mem_closedBall.mpr ha,deck.proj_smul a o⟩)
  · let V (R : ℝ) := p '' ball o R
    have hm : Monotone V := fun _ _ h => image_mono (ball_subset_ball h)
    have hu : univ ⊆ ⋃ R, V R := by
      intro y _
      obtain ⟨e,rfl⟩ := hs y
      exact mem_iUnion.mpr ⟨dist e o + 1,mem_image_of_mem p (mem_ball.mpr (lt_add_one _))⟩
    obtain ⟨R,hR⟩ := isCompact_univ.elim_directed_cover V (fun _ => hp.isOpenMap _ isOpen_ball)
      hu hm.directed_le
    refine ⟨R,fun x => ?_⟩
    obtain ⟨e,he,hx⟩ := hR (mem_univ (p x))
    obtain ⟨a,ha⟩ := deck_transitive hp hx.symm
    exact ⟨a,by rw [← ha,dist_smul]; exact (mem_ball.mp he).le⟩

end General

namespace Total

variable {M : Type} [MetricSpace M] [CompactSpace M]
    {g : M ≃ₜ M} {A : PathAtlas g} {U : PathAtlas g.symm} {h : Continuation A U}
    {hs : Dynamics.HasTwoSidedShadowing g} {x : M}

instance : IsIsometricSMul (deck (proj : Total h hs x → M)) (Total h hs x) :=
  ⟨deck_isometry⟩

instance : LocallyPathConnectedSpace (Total h hs x) := by
  let _ := plane_locally_path A U x
  exact (coords h hs x).symm.locallyPathConnectedSpace

/-- Metric and dynamical data of the actual universal covering. -/
theorem deck_data [PreconnectedSpace M] (hb : SimplyConnectedBasis M)
    {r : ℝ} (hr : 0 < r) (Q : Quantitative A U r)
    {N : ℕ} (hN : 0 < N) {f : M ≃ₜ M} (hg : power f N = g)
    (h : Continuation A U) (hs : Dynamics.HasTwoSidedShadowing g) (x : M) :
    let E := Total h hs x
    let p : E → M := proj
    Surjective p ∧ IsCoveringMap p ∧ SimplyConnectedSpace E ∧ ProperSpace E ∧
      HasSegments E ∧ Nonempty (OrbitNet (deck p) E) ∧
      ∃ (F : E ≃ₜ E) (θ : deck p ≃* deck p), Semiconj p F f ∧ BoundedProduct F ∧
        ∀ (a : deck p) (e : E), F (a • e) = θ a • F e := by
  obtain ⟨ho,hc,hsc⟩ := universal h hs x hb
  have hp := proper h hs hr Q x
  let _ := hp
  let _ := hsc
  let o : Total h hs x := mk (OrbitLeaf.center A x,OrbitLeaf.center U x)
  obtain ⟨y,hy⟩ := ho (f o.proj)
  obtain ⟨F,hF,-⟩ := lift_homeo hc f hy
  exact ⟨ho,hc,hsc,hp,segments h hs hr Q x,orbitNet hc ho o,
    F,deckAut hF,hF,bounded_product hr Q hN hg hF,deckAut_apply hF⟩

end Total

variable {M : Type} [MetricSpace M] [CompactSpace M] [PreconnectedSpace M] {f : M ≃ₜ M}

/-- A direct consequence of the one-sided analytic criterion. -/
theorem HasQuantitativePower.deck_data (H : HasQuantitativePower f)
    (hb : SimplyConnectedBasis M) (x : M) :
    ∃ (L : AtlasPower f) (h : Continuation L.pair.forward L.pair.backward),
      let E := Total h L.pair.fixed.shadowing x
      let p : E → M := Total.proj
      Surjective p ∧ IsCoveringMap p ∧ SimplyConnectedSpace E ∧ ProperSpace E ∧
        HasSegments E ∧ Nonempty (OrbitNet (deck p) E) ∧
        ∃ (F : E ≃ₜ E) (θ : deck p ≃* deck p), Semiconj p F f ∧ BoundedProduct F ∧
          ∀ (a : deck p) (e : E), F (a • e) = θ a • F e := by
  obtain ⟨L,r,hr,Q⟩ := H
  exact ⟨L,Q.continuation hr,Total.deck_data hb hr Q L.positive (f := f) rfl
    (Q.continuation hr) L.pair.fixed.shadowing x⟩

end OneSided.ProductCover
