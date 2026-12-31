module

public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Connected.Clopen

/-!
# Evenly covered sets from inverse sections of uniform radius

We do not impose any finiteness or compactness on the fibers. Existence
of local sections only through points *over the center* is insufficient
to prove exhaustion. Sections through the whole inverse image of the box
are used. Their common domain is obtained by halving a uniform radius.
-/

@[expose] public section

open Metric Set Function Filter Topology
namespace OneSided.ProductCover

variable {E M : Type*} [MetricSpace E] [MetricSpace M] {p : E → M}

/-- The radii are uniform downstairs. The neighborhoods in the last
condition may shrink as the point runs through a fiber. -/
structure Sections (p : E → M) where
  cont : Continuous p
  radius : ℝ
  pos : 0 < radius
  lift : E → M → E
  continuous : ∀ e, ContinuousOn (lift e) (ball (p e) radius)
  right : ∀ e, ∀ y ∈ ball (p e) radius, p (lift e y) = y
  left : ∀ e, ∀ᶠ w in 𝓝 e, lift e (p w) = w

namespace Sections

variable (S : Sections p)

theorem center (e : E) : S.lift e (p e) = e := (S.left e).self_of_nhds

include S in
theorem isOpenMap : IsOpenMap p := by
  intro W hW
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨e,he,rfl⟩
  have hb := ball_mem_nhds (p e) S.pos
  have he' : S.lift e (p e) ∈ W := by rwa [S.center]
  filter_upwards [hb,(S.continuous e).continuousAt hb (hW.mem_nhds he')] with y hy hy'
  exact ⟨_,hy',S.right e y hy⟩

include S in
theorem localHomeo : IsLocalHomeomorph p := by
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro e
  obtain ⟨W,hW,ho,he⟩ := _root_.mem_nhds_iff.mp (S.left e)
  refine ⟨W,ho.mem_nhds he,IsOpenEmbedding.of_continuous_injective_isOpenMap
    (S.cont.comp continuous_subtype_val) ?_ (S.isOpenMap.domRestrict ho)⟩
  intro a b hab
  exact Subtype.ext ((show S.lift e (p a) = a from hW a.2).symm.trans
    ((congrArg (S.lift e) hab).trans (hW b.2)))

include S in
theorem onto [PreconnectedSpace M] [Nonempty E] : Surjective p := by
  have hcl : IsOpen (range p)ᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro q hq
    filter_upwards [ball_mem_nhds q S.pos] with y hy
    rintro ⟨e,rfl⟩
    exact hq ⟨_,S.right e q (mem_ball.mpr ((dist_comm _ _).trans_lt (mem_ball.mp hy)))⟩
  exact range_eq_univ.mp (IsClopen.eq_univ
    ⟨isOpen_compl_iff.mp hcl, S.isOpenMap.isOpen_range⟩ (range_nonempty p))

/-- Two sections through a common lift agree on a connected box.
Consequently the sections based at the center exhaust the inverse image. -/
theorem evenly (q : M) (hq : q ∈ range p) {V : Set M} (hqV : q ∈ V)
    (ho : IsOpen V) (hc : IsPreconnected V) (hV : V ⊆ ball q (S.radius / 2)) :
    IsEvenlyCovered p q (p ⁻¹' {q}) := by
  have hp := S.localHomeo
  let F := p ⁻¹' ({q} : Set M)
  have hv (e : E) (he : p e ∈ V) : V ⊆ ball (p e) S.radius := by
    intro y hy
    exact mem_ball.mpr ((dist_triangle_right y (p e) q).trans_lt
      ((add_lt_add (mem_ball.mp (hV hy)) (mem_ball.mp (hV he))).trans_eq (add_halves _)))
  have eq {e f : E} (he : p e ∈ V) (hf : p f ∈ V) {y : M} (hy : y ∈ V)
      (ha : S.lift e y = S.lift f y) : EqOn (S.lift e) (S.lift f) V :=
    (T2Space.isSeparatedMap p).eqOn_of_comp_eqOn hp.isLocallyInjective hc
      ((S.continuous e).mono (hv e he)) ((S.continuous f).mono (hv f hf))
      (fun t ht => (S.right e t (hv e he ht)).trans (S.right f t (hv f hf ht)).symm) hy ha
  obtain ⟨e,he⟩ := hq
  let _ : Nonempty E := ⟨e⟩
  let _ : Nonempty F := ⟨⟨e,he⟩⟩
  let _ : DiscreteTopology F := (IsDiscrete.of_openPartialHomeomorph p
    (x := q) subset_rfl fun z _ => by
      obtain ⟨φ,hφ,hpφ⟩ := hp z
      exact ⟨φ,hφ,hpφ.symm⟩).1
  have base (a : F) : p a ∈ V := (show p a = q from a.property).symm ▸ hqV
  have center' (a : F) : S.lift a q = a :=
    (congrArg (S.lift a) (show p a = q from a.property).symm).trans (S.center a)
  have proj (a : F) (t : M) (ht : t ∈ V) : p (S.lift a t) = t :=
    S.right a t (hv a (base a) ht)
  let W (a : F) := S.lift a '' V
  have hW (a : F) : IsOpen (W a) := by
    have hsub : p ∘ V.domRestrict (S.lift a) = Subtype.val :=
      funext fun t => proj a t t.property
    have hsec := hp.isOpenEmbedding_of_comp
      (show IsOpenEmbedding (p ∘ V.domRestrict (S.lift a)) by
        rw [hsub]; exact ho.isOpenEmbedding_subtypeVal)
      (continuousOn_iff_continuous_domRestrict.mp ((S.continuous a).mono (hv a (base a))))
    have hh := hsec.isOpen_range
    rw [range_domRestrict] at hh
    exact hh
  have op (a : F) {D : Set M} (hd : D ⊆ V) :
      IsOpen D ↔ IsOpen (p ⁻¹' D ∩ W a) := by
    refine ⟨fun h => (h.preimage S.cont).inter (hW a), fun h => ?_⟩
    have him : p '' (p ⁻¹' D ∩ W a) = D := by
      apply Subset.antisymm
      · rintro _ ⟨_,hw,rfl⟩
        exact hw.1
      intro t ht
      refine ⟨S.lift a t,⟨?_,mem_image_of_mem _ (hd ht)⟩,proj _ _ (hd ht)⟩
      rwa [mem_preimage,proj _ _ (hd ht)]
    exact him ▸ hp.isOpenMap _ h
  have inj (a : F) : (W a).InjOn p := by
    rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩ h
    rw [proj a _ hs,proj a _ ht] at h
    rw [h]
  have surj (a : F) : (W a).SurjOn p V :=
    fun t ht => ⟨_,mem_image_of_mem _ ht,proj a _ ht⟩
  have disj : Pairwise (Disjoint on W) := by
    intro a b hab
    apply disjoint_left.mpr
    rintro _ ⟨s,hs,rfl⟩ ⟨t,ht,h⟩
    have e' : t = s := (proj b _ ht).symm.trans ((congrArg p h).trans (proj a _ hs))
    subst t
    exact hab (Subtype.ext ((center' a).symm.trans
      ((eq (base a) (base b) hs h.symm hqV).trans (center' b))))
  have ex : p ⁻¹' V ⊆ ⋃ a, W a := by
    intro w hw
    let a : F := ⟨S.lift w q,S.right w q (hv w hw hqV)⟩
    have ha : S.lift a q = S.lift w q := center' a
    exact mem_iUnion.mpr ⟨a,_,hw,(eq (base a) hw hqV ha hw).trans (S.center w)⟩
  exact .of_trivialization (t := ho.trivializationDiscrete W V op inj surj disj ex) hqV

include S in
theorem covering [PreconnectedSpace M] [Nonempty E]
    (hb : ∀ e : E, ∀ r : ℝ, 0 < r → IsPreconnected (ball e r)) :
    IsCoveringMap p := by
  intro q
  obtain ⟨e,rfl⟩ := S.onto q
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp
    (S.cont.continuousAt (ball_mem_nhds (p e) (half_pos S.pos)))
  exact S.evenly (p e) (mem_range_self e) (mem_image_of_mem _ (mem_ball_self hr))
    (S.isOpenMap _ isOpen_ball) ((hb e r hr).image _ S.cont.continuousOn)
    (image_subset_iff.mpr hsub)

end Sections
end OneSided.ProductCover
