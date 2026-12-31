module

public import OneSided.LocalHolonomy
public import OneSided.SlideConstruction
public import OneSided.StablePartners

/-!
# Finite reference disks and the backward-volume obstruction

The centers only need compact containment in the basin at time zero.
After a common backward time they are all covered by finitely many
rectangles centered on the repeller. Pushing the corresponding slides
forward supplies projections from a fixed finite family of reference
disks, with a single positive radius for every backward center.
-/

@[expose] public section

open Function Set Metric Filter MeasureTheory
open scoped Topology ENNReal
namespace OneSided

variable {M : Type} [MetricSpace M] {g : M ≃ₜ M} {α : Type*}

namespace Repeller

variable [CompactSpace M] (P : Repeller g)

/-- Compact containment in the basin persists for the entire backward
saturation of a family of centers, including its limit points. -/
theorem backward_closure_subset {c : α → M} (h : closure (range c) ⊆ P.basin) :
    closure {x | ∃ a m, g.symm^[m] (c a) = x} ⊆ P.basin := by
  obtain ⟨n,hn⟩ := isClosed_closure.isCompact.elim_directed_cover
    (fun n : ℕ => g.symm^[n] ⁻¹' P.V)
    (fun n => P.open_V.preimage (g.symm.continuous.iterate n)) h P.increasing.directed_le
  have hsub : {x | ∃ a m, g.symm^[m] (c a) = x} ⊆ g.symm^[n] ⁻¹' closure P.V := by
    rintro _ ⟨a,m,rfl⟩
    apply subset_closure
    rw [← iterate_add_apply]
    exact P.increasing (Nat.le_add_right n m) (hn (subset_closure (mem_range_self a)))
  intro z hz
  refine P.mem_basin.mpr ⟨n+1,?_⟩
  rw [iterate_succ_apply']
  exact P.trapping (closure_minimal hsub (isClosed_closure.preimage
    (g.symm.continuous.iterate n)) hz)

/-- Uniform clearance in the stable leaves implies compact containment
in the ambient basin by local products and unstable saturation. -/
theorem centers_subset (A : PathAtlas g) (U : PathAtlas g.symm)
    (hs : Dynamics.HasTwoSidedShadowing g) {c : α → M} {δ : ℝ} (hd : 0 < δ)
    (hc : ∀ a, A.disk (c a) δ ⊆ P.basin) : closure (range c) ⊆ P.basin := by
  obtain ⟨ε,hε,h⟩ := A.small_intersections U hs hd zero_lt_one
  intro x hx
  obtain ⟨_,ha,⟨a,rfl⟩⟩ := mem_closure_iff.mp hx (ball x ε) isOpen_ball (mem_ball_self hε)
  obtain ⟨w,hw,hu⟩ := h (c a) x (mem_ball.mp ha)
  exact P.unstable (hc a hw) (U.disk_symm hu).1

variable [MeasurableSpace M] [BorelSpace M] (A : PathAtlas g) (U : PathAtlas g.symm)

/-- A finite net on the repeller, followed by a single forward iterate,
gives a common projection radius throughout a neighborhood of any
compact subset of the basin. -/
theorem disk_cover (hs : Dynamics.HasTwoSidedShadowing g)
    {K : Set M} (hk : IsCompact K) (hb : K ⊆ P.basin) {R : ℝ} (hR : 0 < R) :
    ∃ (n : ℕ) (p : Fin n → M) (δ : ℝ), (∀ i, p i ∈ P.R) ∧ 0 < δ ∧
      ∀ z ∈ K, ∀ᶠ w in 𝓝 z, ∃ i, ∃ s ⊆ A.disk (p i) R, DiskSlide A U s (A.disk w δ) := by
  classical
  obtain ⟨ε,r,δ,hε,-,hr,hδ,h⟩ := A.nearby_slide U hs hR
  obtain ⟨t,ht⟩ := P.closed_R.isCompact.elim_finite_subcover
    (fun a : P.R => ball a.val ε) (fun _ => isOpen_ball)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self hε⟩)
  let W := ⋃ a ∈ t, ball a.val ε
  have ho : IsOpen W := isOpen_biUnion fun _ _ => isOpen_ball
  obtain ⟨l,hl⟩ := P.entrance ho ht
  obtain ⟨m,hm⟩ := hk.elim_directed_cover (fun n : ℕ => g.symm^[n] ⁻¹' P.V)
    (fun n => P.open_V.preimage (g.symm.continuous.iterate n)) hb P.increasing.directed_le
  let k := l + m
  have hf : LeftInverse (⇑g) (⇑g.symm) := g.right_inv
  have hin : K ⊆ g.symm^[k] ⁻¹' W := by
    intro z hz
    apply hl
    rw [show k = l + m from rfl,iterate_add_apply,hf.iterate l]
    exact hm hz
  let e := Fintype.equivFin t
  have hp := pow_pos (zero_lt_one.trans_le A.H_ge) k
  refine ⟨_,fun i => g^[k] (e.symm i).val.val,δ/A.H^k,
    fun i => P.forward_mem (e.symm i).val.property k,div_pos hδ hp,?_⟩
  intro z hz
  filter_upwards [(ho.preimage (g.symm.continuous.iterate k)).mem_nhds (hin hz)] with w hw
  obtain ⟨a,ha,hwa⟩ := mem_iUnion₂.mp (show g.symm^[k] w ∈ W from hw)
  have hsw := (h a.val (g.symm^[k] w) ((dist_comm _ _).trans_lt (mem_ball.mp hwa))).advance k
  refine ⟨e ⟨a,ha⟩,_,?_,hsw.mono_target ?_⟩
  · rw [e.symm_apply_apply]
    intro x hx
    have h' := A.forward_disk k (show g.symm^[k] x ∈ A.disk a.val r from hx)
    rw [hf.iterate k] at h'
    exact A.disk_mono _ hr h'
  · intro x hx
    have h' := A.backward_disk k hx
    rwa [mul_div_cancel₀ _ hp.ne'] at h'

end Repeller

variable [MeasurableSpace M] {A : PathAtlas g} {U : PathAtlas g.symm} {P : Repeller g}
  {μ : Measure M} {Small : ℕ → α → Prop} {Covers : α → Prop}

/-- The original geometric family. No reference disks, backward masses,
projection germs or bounds for Jacobians of iterates are fields. -/
structure DiskFamily (A : PathAtlas g) (U : PathAtlas g.symm) (P : Repeller g)
    {α : Type*} (Small : ℕ → α → Prop) (Covers : α → Prop) where
  source : α → Set M
  target : α → Set M
  center : α → M
  ρ : ℝ
  ρ_pos : 0 < ρ
  covered : ∀ a, Covers a → ∃ z, A.disk z ρ ⊆ target a
  original : ∀ a, DiskSlide A U (source a) (target a)
  source_scale : ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, ∀ a, Small k a →
      source a ⊆ A.disk (center a) δ
  centers : closure (range center) ⊆ P.basin

variable [CompactSpace M]

theorem DiskSlide.in_basin {p : M} (hp : p ∈ P.R) {r : ℝ} {s t : Set M}
    (h : DiskSlide A U s t) (hs : s ⊆ A.disk p r) : t ⊆ P.basin := by
  obtain ⟨F,R,hF,ht⟩ := h
  intro y hy
  obtain ⟨x,hx,rfl⟩ := ht hy
  exact P.unstable (P.mem_basin.mpr ⟨0,P.inside (P.stable hp (hs hx).1)⟩) (hF.move x hx).1

theorem DiskSlide.finite_target {s t : Set M} (h : DiskSlide A U s t)
    (D : DiskMeasure A μ) : μ t ≠ ∞ := by
  obtain ⟨F,R,hF,ht⟩ := h
  obtain ⟨y,r,hy⟩ := hF.target
  exact ne_top_of_le_ne_top (D.finite_disk y r) (measure_mono (ht.trans hy.image_subset))

namespace DiskFamily

variable [BorelSpace M] (B : DiskFamily A U P Small Covers)

/-- Construct every volume field from the original family, two path
atlases and the local measure and holonomy estimates. -/
noncomputable def volume (hs : Dynamics.HasTwoSidedShadowing g)
    (D : DiskMeasure A μ) (L : LocalHolonomy A U μ) : AtlasVolumeData A U P μ Small Covers := by
  let h := A.nearby_slide U hs zero_lt_one
  let ε := h.choose
  let r := h.choose_spec.choose
  let R := h.choose_spec.choose_spec.choose
  have hs' := h.choose_spec.choose_spec.choose_spec
  have hε : 0 < ε := hs'.1
  have hr : r ≤ 1 := hs'.2.2.1
  have hR : 0 < R := hs'.2.2.2.1
  let c := P.disk_cover A U hs isClosed_closure.isCompact
    (P.backward_closure_subset B.centers) hR
  let p := c.choose_spec.choose
  have hc := c.choose_spec.choose_spec.choose_spec
  exact {
    source := B.source
    target := B.target
    ρ := B.ρ
    ρ_pos := B.ρ_pos
    covered := B.covered
    target_finite := fun a => (B.original a).finite_target D
    unit_finite := fun x => D.finite_disk x 1
    H := D.H
    H_ge := D.H_ge
    invJac := fun _ => ENNReal.ofReal D.H
    invJac_bound := fun _ => le_rfl
    inverse_change := fun s hm => (D.bound s hm).trans_eq (setLIntegral_const _ _).symm
    original := fun a => L.atlasSlide D (B.original a)
    count := c.choose
    ref := fun i => A.disk (p i) R
    ref_pos := fun i n => D.positive_pullback (p i) hR n
    ref_finite := fun i => D.finite_disk (p i) R
    reference_boxes := by
      intro i
      refine ⟨ball (p i) (ε/2),ε/2,isOpen_ball,⟨_,mem_ball_self (half_pos hε),hc.1 i⟩,
        half_pos hε,?_⟩
      intro x hx y hy hdist
      refine ⟨_,A.disk_mono y hr,L.atlasSlide D (hs'.2.2.2.2 y (p i) ?_)⟩
      linarith [dist_triangle_left y (p i) x,mem_ball.mp hx,U.ambient_dist _ _ hy]
    center := B.center
    source_scale := B.source_scale
    projection_germ := by
      intro z hz
      refine ⟨_,hc.2.1,?_⟩
      filter_upwards [hc.2.2 z hz] with w hw
      obtain ⟨i,s,hsub,hslide⟩ := hw
      exact ⟨hslide.in_basin (hc.1 i) hsub,
        fun _ _ hu => ⟨i,s,hsub,L.atlasSlide D (hslide.mono_target hu)⟩⟩
  }

include B in
/-- The resulting forbidden scale, with no measured chart package. -/
theorem forbidden [ConnectedSpace M] [Nontrivial M] (hs : Dynamics.HasTwoSidedShadowing g)
    (D : DiskMeasure A μ) (L : LocalHolonomy A U μ) :
    ∃ k : ℕ, ∀ a : α, Small k a → ¬ Covers a :=
  (B.volume hs D L).forbidden hs (A.partners U hs)

end DiskFamily
end OneSided
