module

public import OneSided.HolonomyDisks

/-!
# From local holonomy estimates to all pullback branches

Only a time-zero area inequality on short tracks in small disks is
assumed. Every bounded track is conjugate to a short one. The conjugacy
transports null sets and measurable injectivity covers. Thus the majorant
may be set to infinity on the long part of a track. On its short part
the local inequality applies after a countable subdivision of the source.
This works without a finite ambient measure and without global injectivity.
-/

@[expose] public section

open Function MeasureTheory Set Filter
open scoped ENNReal Topology
namespace OneSided

variable {M : Type} [MetricSpace M] [MeasurableSpace M] {g : M ≃ₜ M}
  {A : PathAtlas g} {U : PathAtlas g.symm} {μ : Measure M}
  {s t : Set M} {F : M → M} {R : ℝ}

/-- Finiteness and positivity are intrinsic to stable disks. The
one-step volume bound uses the inverse map. In the forward direction
only preservation of null sets is used. -/
structure DiskMeasure (A : PathAtlas g) (μ : Measure M) where
  finite : ∀ x, ∃ r : ℝ, 0 < r ∧ μ (A.disk x r) ≠ ∞
  positive : ∀ x r, 0 < r → μ (A.disk x r) ≠ 0
  H : ℝ
  H_ge : 1 ≤ H
  bound : ∀ s, MeasurableSet s → μ (g ⁻¹' s) ≤ ENNReal.ofReal H * μ s
  push_null : ∀ s, MeasurableSet s → μ s = 0 → μ (g '' s) = 0

/-- A time-zero bound on injective local unstable holonomies between
small stable disks. The function `J` need only be a majorant. -/
structure LocalHolonomy (A : PathAtlas g) (U : PathAtlas g.symm) (μ : Measure M) where
  ρ : ℝ
  pos : 0 < ρ
  J : M → M → ℝ≥0∞
  near : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x y, y ∈ U.disk x δ →
    J x y ≤ ENNReal.ofReal (1 + ε)
  area : ∀ x y (s : Set M) (F : M → M), MeasurableSet s → Measurable F →
    s ⊆ A.disk x ρ → MapsTo F s (A.disk y ρ) → InjOn F s →
    (∀ z ∈ s, F z ∈ U.disk z ρ) → μ (F '' s) ≤ ∫⁻ z in s, J z (F z) ∂μ

namespace DiskMeasure

variable (D : DiskMeasure A μ)

include D in
theorem push_iterate_null (n : ℕ) (hs : μ s = 0) : μ ((g^[n]) '' s) = 0 := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [iterate_succ', image_comp]
    apply measure_mono_null (image_mono (subset_toMeasurable μ _))
    exact D.push_null _ (measurableSet_toMeasurable μ _) (by rwa [measure_toMeasurable])

theorem pull_iterate_bound [BorelSpace M] (n : ℕ) (hs : MeasurableSet s) :
    μ ((g^[n]) ⁻¹' s) ≤ (ENNReal.ofReal D.H)^n * μ s := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ, preimage_comp, pow_succ', mul_assoc]
    exact (D.bound _ (hs.preimage (g.continuous.iterate n).measurable)).trans
      (mul_le_mul_right ih _)

variable [CompactSpace M]

include D in
theorem finite_disk (x : M) (r : ℝ) : μ (A.disk x r) ≠ ∞ :=
  A.finite_disk_of_local D.finite x r

include D in
theorem positive_pullback [BorelSpace M] (x : M) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    0 < backwardMass g μ (A.disk x r) n := by
  have hfin : μ ((g^[n]) ⁻¹' A.disk x r) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      (D.finite_disk x r)) (D.pull_iterate_bound n (A.measurableSet_leafBall x r))
  apply ENNReal.toReal_pos
  · intro he
    have h := D.push_iterate_null n he
    rw [image_preimage_eq _ (g.surjective.iterate n)] at h
    exact D.positive x r hr h
  · exact hfin

end DiskMeasure

variable [CompactSpace M] [BorelSpace M]

namespace LeafTrack

omit [BorelSpace M] [MeasurableSpace M] in
/-- Once tracks are short, uniqueness of local brackets gives injectivity
on every sufficiently small stable source disk. -/
theorem inj_short {r : ℝ} (hr : 2*r ≤ A.γ) {x : M} (hs : s ⊆ A.disk x r)
    (hf : ∀ z ∈ s, F z ∈ U.disk z r) : InjOn F s := by
  intro z hz w hw he
  have hu := U.disk_symm (hf z hz)
  rw [he] at hu
  exact A.intersection_subsingleton U hr hr x (F w)
    ⟨hs hz,hu⟩ ⟨hs hw,U.disk_symm (hf w hw)⟩

/-- Subdivide in the pulled-back leaf and bring the patches forward.
The number of injectivity regions need not be uniformly bounded. -/
theorem injectivity_cover (h : LeafTrack A U s F R) :
    ∃ V : ℕ → Set M, (⋃ i, V i) = s ∧ (∀ i, MeasurableSet (V i)) ∧
      ∀ i, InjOn F (V i) := by
  have ht : Tendsto (fun n : ℕ => U.θ^n * R) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one U.nonneg U.lt).mul_const R
  let r := A.γ / 2
  have hr : 0 < r := half_pos A.radius_pos
  obtain ⟨n,hn⟩ := (ht.eventually_lt_const hr).exists
  let k := h.pullback n
  obtain ⟨x,d,hx⟩ := k.source
  obtain ⟨c,hc⟩ := A.disk_cover x d hr
  let V (i : ℕ) := (g^[n]) ⁻¹' s ∩ A.disk (c i) r
  have hi (i) : InjOn (pullTrack g n F) (V i) := by
    apply inj_short (A := A) (U := U) (r := r) (x := c i) (by unfold r; linarith)
      inter_subset_right
    exact fun z hz => ⟨(k.move z hz.1).1,(k.move z hz.1).2.trans_lt hn⟩
  have hgf : LeftInverse (⇑g) (⇑g.symm) := g.right_inv
  refine ⟨fun i => (g.symm^[n]) ⁻¹' V i,?_,fun i =>
    (k.domain.inter (A.measurableSet_leafBall _ _)).preimage
      (g.symm.continuous.iterate n).measurable,?_⟩
  · ext y
    rw [mem_iUnion]
    constructor
    · rintro ⟨i,hy⟩
      have he : g^[n] (g.symm^[n] y) ∈ s := hy.1
      rwa [hgf.iterate n] at he
    · intro hy
      have hy' : g.symm^[n] y ∈ (g^[n]) ⁻¹' s := by rwa [mem_preimage,hgf.iterate n]
      obtain ⟨i,hyi⟩ := hc _ (hx hy')
      exact ⟨i,hy',hyi⟩
  · intro i y hy z hz he
    apply (hgf.iterate n).injective
    apply hi i hy hz
    unfold pullTrack
    rw [hgf.iterate n,hgf.iterate n,he]

end LeafTrack

namespace LocalHolonomy

variable (L : LocalHolonomy A U μ)

/-- Use the local majorant on a small track. Large tracks only need a
null-set estimate, since each fixed track eventually becomes small. -/
noncomputable def majorant (F : M → M) (x : M) : ℝ≥0∞ := by
  classical
  exact if F x ∈ U.disk x (min L.ρ (A.γ/2)) then L.J x (F x) else ∞

/-- Subdivision of both leaves reduces a short track to the local estimate. -/
theorem short_area (h : LeafTrack A U s F R) {v : Set M} (hv : v ⊆ s) (hm : MeasurableSet v)
    (hn : ∀ z ∈ v, F z ∈ U.disk z (min L.ρ (A.γ/2))) :
    μ (F '' v) ≤ ∫⁻ z in v, L.majorant F z ∂μ := by
  classical
  let r := min L.ρ (A.γ/2)
  have hr : 0 < r := lt_min L.pos (half_pos A.radius_pos)
  have hρ : r ≤ L.ρ := min_le_left _ _
  obtain ⟨x,a,hx⟩ := h.source
  obtain ⟨y,b,hy⟩ := h.target
  obtain ⟨c,hc⟩ := A.disk_cover x a hr
  obtain ⟨d,hd⟩ := A.disk_cover y b hr
  let V (i : ℕ) := v ∩ A.disk (c i.unpair.1) r ∩ F ⁻¹' A.disk (d i.unpair.2) r
  have hV : (⋃ i, V i) = v := by
    ext z
    rw [mem_iUnion]
    constructor
    · exact fun ⟨_,hz⟩ => hz.1.1
    · intro hz
      obtain ⟨i,hi⟩ := hc _ (hx (hv hz))
      obtain ⟨j,hj⟩ := hd _ (hy (hv hz))
      refine ⟨Nat.pair i j,?_⟩
      unfold V
      rw [Nat.unpair_pair]
      exact ⟨⟨hz,hi⟩,hj⟩
  have hmV (i : ℕ) : MeasurableSet (V i) :=
    (hm.inter (A.measurableSet_leafBall _ _)).inter
      ((A.measurableSet_leafBall _ _).preimage h.measurable)
  let W := disjointed V
  have hw : (⋃ i, W i) = v := iUnion_disjointed.trans hV
  have hmW : ∀ i, MeasurableSet (W i) := MeasurableSet.disjointed hmV
  have hb (i : ℕ) : μ (F '' W i) ≤ ∫⁻ z in W i, L.majorant F z ∂μ := by
    have hi : W i ⊆ V i := disjointed_subset V i
    have hs : W i ⊆ A.disk (c i.unpair.1) r := fun _ hz => (hi hz).1.2
    have hu : ∀ z ∈ W i, F z ∈ U.disk z r := fun _ hz => hn _ (hi hz).1.1
    have hinj := LeafTrack.inj_short (A := A) (U := U)
      (by linarith [show r ≤ A.γ / 2 from min_le_right _ _]) hs hu
    refine (L.area _ (d i.unpair.2) _ F (hmW i) h.measurable
      (hs.trans (A.disk_mono _ hρ)) (fun _ hz => A.disk_mono _ hρ (hi hz).2)
      hinj (fun _ hz => U.disk_mono _ hρ (hu _ hz))).trans ?_
    apply setLIntegral_mono' (hmW i)
    intro z hz
    unfold majorant
    rw [ite_eq_left (hu _ hz)]
  rw [← hw, image_iUnion, lintegral_iUnion hmW (disjoint_disjointed V)]
  exact (measure_iUnion_le _).trans (tsum_le_tsum hb)

include L in
/-- Pull a bounded slide back to the short regime, apply the area
estimate there and push the resulting null set forward. -/
theorem image_null (D : DiskMeasure A μ) (h : LeafTrack A U s F R)
    {v : Set M} (hv : v ⊆ s) (hm : MeasurableSet v) (hzero : μ v = 0) : μ (F '' v) = 0 := by
  have ht : Tendsto (fun n : ℕ => U.θ^n * R) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one U.nonneg U.lt).mul_const R
  obtain ⟨n,hn⟩ := (ht.eventually_lt_const (lt_min L.pos (half_pos A.radius_pos))).exists
  have hnull := D.pull_iterate_bound n hm
  rw [hzero,mul_zero,nonpos_iff_eq_zero] at hnull
  have k := h.pullback n
  have ha := L.short_area k (preimage_mono hv) (hm.preimage (g.continuous.iterate n).measurable)
    (fun z hz => ⟨(k.move z (preimage_mono hv hz)).1,
      (k.move z (preimage_mono hv hz)).2.trans_lt hn⟩)
  rw [Measure.restrict_eq_zero.mpr hnull,lintegral_zero_measure,nonpos_iff_eq_zero] at ha
  apply measure_mono_null _ (D.push_iterate_null n ha)
  rintro _ ⟨x,hx,rfl⟩
  have hf := (show LeftInverse (⇑g) (⇑g.symm) from g.right_inv).iterate n
  exact ⟨_,⟨g.symm^[n] x,by rwa [mem_preimage,hf],rfl⟩,by unfold pullTrack; rw [hf,hf]⟩

/-- A global bound on measurable restrictions, obtained by separating
the short and long parts according to actual unstable displacement. -/
theorem image_bound (D : DiskMeasure A μ) (h : LeafTrack A U s F R)
    {v : Set M} (hv : v ⊆ s) (hm : MeasurableSet v) :
    μ (F '' v) ≤ ∫⁻ z in v, L.majorant F z ∂μ := by
  classical
  let E := {z | F z ∈ U.disk z (min L.ρ (A.γ/2))}
  have he : MeasurableSet E := U.measurable_tracks h.measurable _
  have hdiff : MeasurableSet (v \ E) := hm.diff he
  have hshort := L.short_area h (inter_subset_left.trans hv) (hm.inter he) (fun _ hz => hz.2)
  have hlong : μ (F '' (v \ E)) ≤ ∫⁻ z in v \ E, L.majorant F z ∂μ := by
    by_cases hz : μ (v \ E) = 0
    · rw [L.image_null D h (sdiff_subset.trans hv) hdiff hz]
      exact zero_le
    · apply le_trans (le_top : _ ≤ (∞ : ℝ≥0∞))
      rw [← ENNReal.top_mul hz, ← setLIntegral_const]
      apply setLIntegral_mono' hdiff
      intro z hz
      unfold majorant
      rw [ite_eq_right (show ¬F z ∈ U.disk z (min L.ρ (A.γ/2)) from hz.2)]
  have hd : Disjoint (v ∩ E) (v \ E) := Set.disjoint_left.mpr fun _ ha hb => hb.2 ha.2
  have hu : (v ∩ E) ∪ (v \ E) = v := inter_union_sdiff v E
  rw [← hu, image_union, lintegral_union hdiff hd]
  exact (measure_union_le _ _).trans (add_le_add hshort hlong)

theorem branch (D : DiskMeasure A μ) (h : LeafTrack A U s F R) (ht : t ⊆ F '' s) :
    BranchChange μ s t (L.majorant F) := by
  obtain ⟨V,he,hm,hi⟩ := h.injectivity_cover
  exact ⟨F,V,ht,he,hm,hi,fun _ hv hmv _ => L.image_bound D h hv hmv⟩

include L in
/-- Every pullback uses the same local estimate. The maps witnessing
the changes of variables are exactly the conjugates of the original map. -/
theorem atlasSlide (D : DiskMeasure A μ) (h : DiskSlide A U s t) : AtlasSlide U μ s t := by
  obtain ⟨F,R,hF,ht⟩ := h
  obtain ⟨x,r,hx⟩ := hF.source
  refine ⟨ne_top_of_le_ne_top (D.finite_disk x r) (measure_mono hx),F,R,
    fun n => L.majorant (pullTrack g n F),ht,hF.move,?_,?_⟩
  · intro n
    apply L.branch D (hF.pullback n)
    intro y hy
    obtain ⟨z,hz,he⟩ := ht hy
    refine ⟨g.symm^[n] z,?_,?_⟩
    · rwa [mem_preimage,(show LeftInverse (⇑g) (⇑g.symm) from g.right_inv).iterate n]
    · unfold pullTrack
      rw [(show LeftInverse (⇑g) (⇑g.symm) from g.right_inv).iterate n,he,
        (show LeftInverse (⇑g.symm) (⇑g) from g.left_inv).iterate n]
  intro ε hε
  obtain ⟨δ,hδ,hnear⟩ := L.near ε hε
  refine ⟨min δ (min L.ρ (A.γ/2)),lt_min hδ (lt_min L.pos (half_pos A.radius_pos)),?_⟩
  intro n z hz hd
  have ha := ((hF.pullback n).move z hz).1
  dsimp only [majorant]
  rw [ite_eq_left (show pullTrack g n F z ∈ U.disk z (min L.ρ (A.γ/2))
    from ⟨ha,(lt_min_iff.mp hd).2⟩)]
  exact hnear _ _ ⟨ha,(lt_min_iff.mp hd).1⟩

end LocalHolonomy
end OneSided
