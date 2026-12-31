module

public import OneSided.AtlasVolume

/-!
# Disks and tracks between stable leaves

Disk membership with a moving center is Borel by closed reachability.
Properness of the intrinsic leaf gives finiteness on all bounded disks
from finiteness on a neighborhood of each point. A track is a Borel map
from part of one bounded stable disk into another, with uniformly bounded
unstable displacement. No area estimate is included in a track.
-/

@[expose] public section

open MeasureTheory Set Metric Function TopologicalSpace
open scoped ENNReal
namespace OneSided

variable {M : Type} [MetricSpace M] {g : M ≃ₜ M} {x y : M} {r s : ℝ}

namespace PathAtlas

variable (A : PathAtlas g) [CompactSpace M]

omit [CompactSpace M] in
theorem disk_mono (x : M) (h : r ≤ s) : A.disk x r ⊆ A.disk x s :=
  fun _ hy => ⟨hy.1,hy.2.trans_le h⟩

theorem disk_subset_ball (x : M) (r : ℝ) : A.disk x r ⊆ ball x r := by
  intro y hy
  exact mem_ball.mpr ((dist_comm _ _).trans_lt ((A.ambient_dist _ _ hy.1).trans_lt hy.2))

theorem disk_symm (hy : y ∈ A.disk x r) : x ∈ A.disk y r := by
  have h := (A.realizes hy.1).symm
  exact ⟨A.asymptotic h, (A.leafDist_le h).trans_lt hy.2⟩

theorem inverse_iterate_bound (h : Asymptotic g y x) (n : ℕ) :
    Asymptotic g (g.symm^[n] y) (g.symm^[n] x) ∧
      A.leafDist (g.symm^[n] x) (g.symm^[n] y) ≤ A.H ^ n * A.leafDist x y := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', pow_succ', mul_assoc]
    obtain ⟨h₁,h₂⟩ := A.inverse_lip _ _ ih.1
    exact ⟨h₁,h₂.trans (mul_le_mul_of_nonneg_left ih.2 (zero_le_one.trans A.H_ge))⟩

theorem backward_disk (n : ℕ) (hy : y ∈ A.disk x r) :
    g.symm^[n] y ∈ A.disk (g.symm^[n] x) (A.H^n * r) := by
  obtain ⟨h,hb⟩ := A.inverse_iterate_bound hy.1 n
  exact ⟨h,hb.trans_lt (mul_lt_mul_of_pos_left hy.2 (pow_pos (zero_lt_one.trans_le A.H_ge) n))⟩

theorem forward_disk (n : ℕ) (hy : y ∈ A.disk x r) : g^[n] y ∈ A.disk (g^[n] x) r := by
  obtain ⟨h,hb⟩ := A.iterate_dist_bound le_rfl hy.1 n
  exact ⟨h,(hb.trans (mul_le_of_le_one_left (A.realizes hy.1).nonneg
    (pow_le_one₀ A.nonneg A.lt.le))).trans_lt hy.2⟩

/-- A disk of any radius on a single leaf is covered by countably
many disks of a prescribed smaller radius on that leaf. -/
theorem disk_cover (x : M) (r : ℝ) (hs : 0 < s) :
    ∃ c : ℕ → M, ∀ y ∈ A.disk x r, ∃ i, y ∈ A.disk (c i) s := by
  let : Nonempty (OrbitLeaf A x) := ⟨OrbitLeaf.center A x⟩
  obtain ⟨u,hu⟩ := exists_dense_seq (OrbitLeaf A x)
  refine ⟨fun i => (u i).pt,fun y hy => ?_⟩
  let p : OrbitLeaf A x := ⟨y,hy.1⟩
  obtain ⟨i,hi⟩ := Metric.denseRange_iff.mp hu p s hs
  have hd := (u i).reach_dist p
  exact ⟨i,A.asymptotic hd,(A.leafDist_le hd).trans_lt ((dist_comm _ _).trans_lt hi)⟩

variable [MeasurableSpace M]

/-- An intrinsic finiteness test, without any ambient local finiteness. -/
theorem finite_disk_of_local {μ : Measure M}
    (h : ∀ z, ∃ δ : ℝ, 0 < δ ∧ μ (A.disk z δ) ≠ ∞) (x : M) (r : ℝ) :
    μ (A.disk x r) ≠ ∞ := by
  choose δ hδ hf using h
  let p := OrbitLeaf.center A x
  let V (z : OrbitLeaf A x) := ball z (δ z.pt)
  have cov : closedBall p r ⊆ ⋃ z, V z :=
    fun z _ => mem_iUnion.mpr ⟨z,mem_ball_self (hδ z.pt)⟩
  obtain ⟨t,ht⟩ := (p.compact_ball r).elim_finite_subcover V (fun _ => isOpen_ball) cov
  have sub : A.disk x r ⊆ ⋃ z ∈ t, A.disk z.pt (δ z.pt) := by
    intro y hy
    let u : OrbitLeaf A x := ⟨y,hy.1⟩
    have hu : u ∈ closedBall p r :=
      mem_closedBall.mpr ((dist_comm _ _).le.trans hy.2.le)
    obtain ⟨z,hz,hu'⟩ := mem_iUnion₂.mp (ht hu)
    have hzu := z.reach_dist u
    exact mem_iUnion₂.mpr ⟨z,hz,A.asymptotic hzu,(A.leafDist_le hzu).trans_lt
      ((dist_comm _ _).trans_lt (mem_ball.mp hu'))⟩
  exact ne_top_of_le_ne_top (measure_biUnion_ne_top t.finite_toSet (fun i _ => hf i.pt))
    (measure_mono sub)

variable [BorelSpace M]

/-- Both endpoints of the intrinsic distance may vary. -/
theorem measurable_tracks {F : M → M} (hF : Measurable F) (r : ℝ) :
    MeasurableSet {x | F x ∈ A.disk x r} := by
  have he : {x | F x ∈ A.disk x r} =
      ⋃ n : ℕ, {x | Reach g A.θ (r - 1 / ((n : ℝ) + 1)) x (F x)} := by
    ext x
    simp only [disk, A.leafBall_eq_iUnion, mem_ofPred_eq, mem_iUnion]
  rw [he]
  exact MeasurableSet.iUnion fun _ => (measurable_const.prodMk (measurable_id.prodMk hF))
    (reach_closed g A.θ).measurableSet

end PathAtlas

variable [MeasurableSpace M]

/-- The conjugate of a map at backward time `n`. -/
def pullTrack (g : M ≃ₜ M) (n : ℕ) (F : M → M) (x : M) : M :=
  g.symm^[n] (F (g^[n] x))

/-- Bounded Borel transport between two stable leaves. -/
structure LeafTrack (A : PathAtlas g) (U : PathAtlas g.symm) (s : Set M)
    (F : M → M) (R : ℝ) : Prop where
  domain : MeasurableSet s
  measurable : Measurable F
  source : ∃ x r, s ⊆ A.disk x r
  target : ∃ y r, MapsTo F s (A.disk y r)
  move : ∀ x ∈ s, Asymptotic g.symm (F x) x ∧ U.leafDist x (F x) ≤ R

/-- The image may strictly contain the designated target. -/
def DiskSlide (A : PathAtlas g) (U : PathAtlas g.symm) (s t : Set M) : Prop :=
  ∃ F R, LeafTrack A U s F R ∧ t ⊆ F '' s

variable [CompactSpace M] [BorelSpace M] {A : PathAtlas g} {U : PathAtlas g.symm}
  {s t : Set M} {F : M → M} {R : ℝ}

namespace LeafTrack

theorem pullback (h : LeafTrack A U s F R) (n : ℕ) :
    LeafTrack A U ((g^[n]) ⁻¹' s) (pullTrack g n F) (U.θ ^ n * R) := by
  have hf : LeftInverse (⇑g.symm) (⇑g) := g.left_inv
  refine ⟨h.domain.preimage (g.continuous.iterate n).measurable,
    (g.symm.continuous.iterate n).measurable.comp
      (h.measurable.comp (g.continuous.iterate n).measurable),?_,?_,?_⟩
  · obtain ⟨x,r,hx⟩ := h.source
    refine ⟨g.symm^[n] x,A.H^n*r,fun y hy => ?_⟩
    have hy' := A.backward_disk n (hx (show g^[n] y ∈ s from hy))
    rwa [hf.iterate n] at hy'
  · obtain ⟨y,r,hy⟩ := h.target
    exact ⟨g.symm^[n] y,A.H^n*r,fun _ hx => A.backward_disk n (hy hx)⟩
  intro x hx
  obtain ⟨ha,hb⟩ := h.move (g^[n] x) hx
  obtain ⟨hc,hd⟩ := U.iterate_dist_bound le_rfl ha n
  rw [hf.iterate n] at hc hd
  exact ⟨hc,hd.trans (mul_le_mul_of_nonneg_left hb (pow_nonneg U.nonneg _))⟩

theorem advance (h : LeafTrack A U s F R) (n : ℕ) :
    LeafTrack A U ((g.symm^[n]) ⁻¹' s) (pullTrack g.symm n F) (U.H ^ n * R) := by
  have hf : LeftInverse (⇑g) (⇑g.symm) := g.right_inv
  refine ⟨h.domain.preimage (g.symm.continuous.iterate n).measurable,
    (g.continuous.iterate n).measurable.comp
      (h.measurable.comp (g.symm.continuous.iterate n).measurable),?_,?_,?_⟩
  · obtain ⟨x,r,hx⟩ := h.source
    refine ⟨g^[n] x,r,fun y hy => ?_⟩
    have hy' := A.forward_disk n (hx (show g.symm^[n] y ∈ s from hy))
    rwa [hf.iterate n] at hy'
  · obtain ⟨y,r,hy⟩ := h.target
    exact ⟨g^[n] y,r,fun _ hx => A.forward_disk n (hy hx)⟩
  intro x hx
  obtain ⟨ha,hb⟩ := h.move (g.symm^[n] x) hx
  obtain ⟨hc,hd⟩ := U.inverse_iterate_bound ha n
  change Asymptotic g.symm (g^[n] _) (g^[n] (g.symm^[n] x)) at hc
  change U.leafDist (g^[n] (g.symm^[n] x)) (g^[n] _) ≤ _ at hd
  rw [hf.iterate n] at hc hd
  exact ⟨hc,hd.trans (mul_le_mul_of_nonneg_left hb (pow_nonneg (zero_le_one.trans U.H_ge) _))⟩

end LeafTrack

namespace DiskSlide

omit [CompactSpace M] [BorelSpace M] in
theorem mono_target (h : DiskSlide A U s t) {v : Set M} (hv : v ⊆ t) : DiskSlide A U s v := by
  obtain ⟨F,R,hF,ht⟩ := h
  exact ⟨F,R,hF,hv.trans ht⟩

theorem advance (h : DiskSlide A U s t) (n : ℕ) :
    DiskSlide A U ((g.symm^[n]) ⁻¹' s) ((g.symm^[n]) ⁻¹' t) := by
  obtain ⟨F,R,hF,ht⟩ := h
  refine ⟨_,_,hF.advance n,fun y hy => ?_⟩
  obtain ⟨x,hx,he⟩ := ht hy
  refine ⟨g^[n] x,?_,?_⟩
  · rwa [mem_preimage,(show LeftInverse (⇑g.symm) (⇑g) from g.left_inv).iterate n]
  · unfold pullTrack
    change g^[n] (F (g.symm^[n] (g^[n] x))) = y
    rw [(show LeftInverse (⇑g.symm) (⇑g) from g.left_inv).iterate n,he,
      (show LeftInverse (⇑g) (⇑g.symm) from g.right_inv).iterate n]

end DiskSlide
end OneSided
