module

public import OneSided.HausdorffDisks
public import OneSided.LeafLength

/-!
# Short bracket secants imply the scalar area estimate

The bracket is continuous in the intrinsic metrics. A bound on ambient
secants in a neighborhood of each source point controls the intrinsic
secants there by mapping short minimizing paths. Countably many local
Lipschitz estimates then bound the Hausdorff measure of the entire image.
-/

@[expose] public section

open Set Function MeasureTheory Metric Filter Topology TopologicalSpace unitInterval
open scoped ENNReal NNReal
namespace OneSided

private theorem hausdorff_image_local {X Y : Type} [MetricSpace X] [MetricSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    [SecondCountableTopology X] {f : X → Y} {s : Set X} (hs : MeasurableSet s)
    (d : ℕ) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ z ∈ s, ∀ᶠ p : X × X in 𝓝 (z,z), dist (f p.1) (f p.2) ≤ L * dist p.1 p.2) :
    Measure.hausdorffMeasure d (f '' s) ≤ ENNReal.ofReal (L^d) * Measure.hausdorffMeasure d s := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  let : Nonempty s := hne.to_subtype
  choose W ho hz hW using fun z : s => exists_nhds_square (h z z.property)
  obtain ⟨c,hc⟩ := (HereditarilyLindelofSpace.isLindelof s).indexed_countable_subcover W ho
    (fun z hz' => mem_iUnion.mpr ⟨⟨z,hz'⟩,hz _⟩)
  let V (n : ℕ) := s ∩ W (c n)
  let T := disjointed V
  have ht : (⋃ n, T n) = s := by
    rw [show T = disjointed V from rfl,iUnion_disjointed]
    exact (iUnion_subset fun _ => inter_subset_left).antisymm (fun _ hu =>
      let ⟨i,hi⟩ := mem_iUnion.mp (hc hu); mem_iUnion.mpr ⟨i,hu,hi⟩)
  have hm : ∀ n, MeasurableSet (T n) :=
    MeasurableSet.disjointed fun _ => hs.inter (ho _).measurableSet
  have hb (i) : Measure.hausdorffMeasure d (f '' T i) ≤
      ENNReal.ofReal (L^d) * Measure.hausdorffMeasure d (T i) := by
    let K : ℝ≥0 := ⟨L,hL⟩
    have hl : LipschitzOnWith K f (T i) := LipschitzOnWith.of_dist_le_mul fun _ hu _ hv =>
      hW (c i) (mk_mem_prod (disjointed_subset V i hu).2 (disjointed_subset V i hv).2)
    have h' := hl.hausdorffMeasure_image_le (Nat.cast_nonneg d)
    rw [ENNReal.rpow_natCast,← ENNReal.ofReal_coe_nnreal] at h'
    rw [ENNReal.ofReal_pow hL]
    exact h'
  rw [← ht,image_iUnion,measure_iUnion (disjoint_disjointed V) hm,← ENNReal.tsum_mul_left]
  exact (measure_iUnion_le _).trans (tsum_le_tsum hb)

variable {M : Type} [MetricSpace M] {g : M ≃ₜ M} {A : PathAtlas g} {U : PathAtlas g.symm}

namespace LocalRectangle

variable (B : LocalRectangle A U)

/-- Keep the continuous bracket and ensure the smaller domain is
contained in the interior of the original one. -/
noncomputable def inner : LocalRectangle A U where
  r := B.r
  ε := B.ε/2
  r_pos := B.r_pos
  pos := half_pos B.pos
  small := B.small
  meet := B.meet
  spec := fun x y h => B.spec x y (h.trans (half_le_self B.pos.le))
  continuous := B.continuous.mono fun _ hp => le_trans hp (half_le_self B.pos.le)

open OrbitLeaf

variable {x y : M}

/-- The bracket lifted to the target leaf. The arbitrary extension
outside the domain will not enter any local estimate. -/
noncomputable def lift (y : M) (p : OrbitLeaf A x) : OrbitLeaf A y :=
  if h : dist y p.pt ≤ B.ε then ⟨B.meet y p.pt,A.asymptotic (B.spec _ _ h).1⟩ else center A y

theorem lift_pt {p : OrbitLeaf A x} (h : dist y p.pt ≤ B.ε) :
    (B.lift y p).pt = B.meet y p.pt := by
  unfold lift
  rw [dite_eq_left h]

theorem lift_core (y : M) (p : OrbitLeaf A x) : (B.lift y p).pt ∈ orbitCore g A.γ y := by
  by_cases h : dist y p.pt ≤ B.ε
  · rw [B.lift_pt h]
    intro n
    exact ((B.spec _ _ h).1.symm.estimate n).trans
      ((mul_le_of_le_one_left B.r_pos.le (pow_le_one₀ A.nonneg A.lt.le)).trans
        (by linarith [B.small,B.r_pos]))
  unfold lift
  rw [dite_eq_right h]
  exact A.core_center _

variable [CompactSpace M]

theorem lift_continuousAt {z : OrbitLeaf A x} (hz : dist y z.pt < B.ε) :
    ContinuousAt (B.lift y) z := by
  have h : ∀ᶠ p : OrbitLeaf A x in 𝓝 z, dist y p.pt ≤ B.ε :=
    ((continuous_const.dist continuous_pt).continuousAt.eventually_lt_const hz).mono fun _ hp => hp.le
  have hcont : ContinuousAt (fun p : OrbitLeaf A x => (B.lift y p).pt) z := by
    have hc : ContinuousAt (fun p : OrbitLeaf A x => B.meet y p.pt) z :=
      (B.continuous.comp (f := fun p : OrbitLeaf A x => (y,p.pt))
        (continuous_const.prodMk continuous_pt).continuousOn
        (s := {p : OrbitLeaf A x | dist y p.pt ≤ B.ε}) (fun _ h => h)).continuousAt h
    exact hc.congr (h.mono fun _ hp => (B.lift_pt hp).symm)
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hb⟩ := Metric.continuousAt_iff.mp hcont
    (min (min A.δ A.γ) (ε/A.C))
    (lt_min (lt_min A.small_pos A.radius_pos) (div_pos hε A.C_pos))
  refine ⟨δ,hδ,fun {p} hp => ?_⟩
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (hb hp)
  have hh := core_pullback A 0 (B.lift_core y p) (B.lift_core y z) h₁
  rw [pow_zero,one_mul,iterate_zero_apply,iterate_zero_apply] at hh
  exact ((B.lift y p).dist_le (B.lift y z) hh).trans_lt
    ((mul_comm _ _).trans_lt ((lt_div_iff₀ A.C_pos).mp h₂))

/-- An upper bound on ambient distance along short arcs gives the
intrinsic estimate with the same factor. -/
theorem lift_bound {z : OrbitLeaf A x} (hz : dist y z.pt < B.ε) {L : ℝ} (hL : 0 ≤ L)
    (hb : ∀ᶠ p : OrbitLeaf A x × OrbitLeaf A x in 𝓝 (z,z),
      dist (B.meet y p.1.pt) (B.meet y p.2.pt) ≤ L * dist p.1.pt p.2.pt) :
    ∀ᶠ p : OrbitLeaf A x × OrbitLeaf A x in 𝓝 (z,z),
      dist (B.lift y p.1) (B.lift y p.2) ≤ L * dist p.1 p.2 := by
  have hn : ∀ᶠ p : OrbitLeaf A x in 𝓝 z, dist y p.pt ≤ B.ε :=
    ((continuous_const.dist continuous_pt).continuousAt.eventually_lt_const hz).mono fun _ hp => hp.le
  obtain ⟨V,ho,hz',hv⟩ := exists_nhds_square (hb.and (prod_mem_nhds hn hn))
  obtain ⟨r,hr,hrV⟩ := Metric.isOpen_iff.mp ho z hz'
  have hnear := ball_mem_nhds z (show 0 < r / 3 by positivity)
  filter_upwards [prod_mem_nhds hnear hnear] with p hp
  obtain ⟨c,hc,ha,hb',hpath⟩ := (p.1.least_ambient_speed p.2).1
  have him (s : I) : c s ∈ V := by
    apply hrV
    have hst := subarc_bound c hc hpath s 0
    rw [ha,Subtype.dist_eq,Real.dist_eq,show ((0 : I) : ℝ) = 0 from rfl,sub_zero,
      abs_of_nonneg s.property.1] at hst
    have hsp := hst.trans (mul_le_of_le_one_right dist_nonneg s.property.2)
    apply mem_ball.mpr
    linarith only [hsp,dist_triangle_right p.1 p.2 z,dist_triangle (c s) p.1 z,
      mem_ball.mp hp.1,mem_ball.mp hp.2]
  apply OrbitLeaf.dist_le
  refine ⟨fun s => (B.lift y (c s)).pt,by simp only [ha],by simp only [hb'],?_⟩
  intro n s t
  apply (A.contract y _ _ (B.lift_core _ _) (B.lift_core _ _) n).trans
  obtain ⟨hsec,hs,ht⟩ := hv (mk_mem_prod (him s) (him t))
  rw [B.lift_pt hs,B.lift_pt ht,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hsec.trans (mul_le_mul_of_nonneg_left
    (hpath s t) hL)) (pow_nonneg A.nonneg _)

/-- Ambient upper secants with asymptotically unit constant, only
at points with short unstable displacement. -/
def ShortSecants (B : LocalRectangle A U) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ x y (z : OrbitLeaf A x), dist y z.pt < B.ε → B.meet y z.pt ∈ U.disk z.pt δ →
      ∀ᶠ p : OrbitLeaf A x × OrbitLeaf A x in 𝓝 (z,z),
        dist (B.meet y p.1.pt) (B.meet y p.2.pt) ≤ (1 + ε) * dist p.1.pt p.2.pt

variable [MeasurableSpace M] [BorelSpace M] {d : ℕ}

/-- No global Lipschitz or area formula for the bracket is assumed.
The local upper estimate can be on a different neighborhood of each
point, arbitrarily small relative to its unstable displacement. -/
theorem intrinsic_areaBound (D : A.HausdorffDisks d)
    (h : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x y (z : OrbitLeaf A x), dist y z.pt < B.ε → B.meet y z.pt ∈ U.disk z.pt δ →
        ∀ᶠ p : OrbitLeaf A x × OrbitLeaf A x in 𝓝 (z,z),
          dist (B.lift y p.1) (B.lift y p.2) ≤ (1 + ε) * dist p.1 p.2) :
    B.inner.AreaBound D.volumes.total := by
  apply D.volumes.areaBound
  intro ε hε
  have ht : Tendsto (fun t : ℝ => (1+t)^d) (𝓝[>] 0) (𝓝 1) := by
    have hu : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (hu.const_add 1).pow d
  obtain ⟨e,he,he'⟩ := (eventually_mem_nhdsWithin.and
    (ht.eventually_lt_const (lt_add_of_pos_right 1 hε))).exists
  obtain ⟨δ,hδ,hsec⟩ := h e he
  refine ⟨δ,hδ,fun x y s hm hs hn hmove => ?_⟩
  let V := (pt : OrbitLeaf A x → M) ⁻¹' s
  have hnear (u) (hu : u ∈ s) : dist y u < B.ε :=
    (hn u hu).trans_lt (half_lt_self B.pos)
  have him : (pt : OrbitLeaf A y → M) ⁻¹' (B.inner.meet y '' s) ⊆ B.lift y '' V := by
    intro q hq
    obtain ⟨u,hu,heq⟩ := hq
    let p : OrbitLeaf A x := ⟨u,(hs hu).1⟩
    exact ⟨p,hu,OrbitLeaf.ext ((B.lift_pt (p := p) (hnear u hu).le).trans heq)⟩
  change A.leafMass d y _ ≤ ENNReal.ofReal (1 + ε) * A.leafMass d x _
  rw [A.leafMass_apply,A.leafMass_apply]
  have hmV : MeasurableSet V := hm.preimage continuous_pt.measurable
  apply (measure_mono him).trans
  apply (hausdorff_image_local hmV d (show 0 ≤ 1 + e from add_nonneg zero_le_one he.le) ?_).trans
  · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal he'.le) _
  intro p hp
  exact hsec x y p (hnear p.pt hp) (hmove p.pt hp)

/-- Pairwise ambient secants suffice in place of intrinsic estimates. -/
theorem areaBound (D : A.HausdorffDisks d) (h : B.ShortSecants) :
    B.inner.AreaBound D.volumes.total := by
  apply B.intrinsic_areaBound D
  intro ε he
  obtain ⟨δ,hδ,hs⟩ := h ε he
  exact ⟨δ,hδ,fun x y z hz hu => B.lift_bound hz (add_nonneg zero_le_one he.le)
    (hs x y z hz hu)⟩

end LocalRectangle
end OneSided
