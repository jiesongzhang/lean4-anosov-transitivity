module

public import OneSided.SlideSlice

/-!
# Coherent germs near closed disks

Suppose a continuous disk map takes values on a single intrinsic leaf
and has uniformly short unstable legs. The bracket based at a nearest
point gives a single extension. Nearest points can jump, but uniqueness
of local rectangles identifies this extension locally with a bracket
based at a fixed point. This includes the boundary of the disk.
-/

@[expose] public section

open Function Set Metric Filter Topology

namespace OneSided.LocalRectangle
open OrbitLeaf

variable {M X : Type} [MetricSpace M] [CompactSpace M] {g : M ≃ₜ M}
  {A : PathAtlas g} {U : PathAtlas g.symm} {y : M}
  (B : LocalRectangle A U)

noncomputable def through (v : OrbitLeaf A y) (p : M) : OrbitLeaf A y :=
  if h : dist v.pt p ≤ B.ε then v.fromPoint (B.meet v.pt p)
    ⟨_,(B.spec _ _ h).1⟩ else v

omit [CompactSpace M] in
theorem through_pt {v : OrbitLeaf A y} {p : M} (h : dist v.pt p ≤ B.ε) :
    (B.through v p).pt = B.meet v.pt p := by
  rw [through,dite_eq_left h]
  rfl

theorem through_spec {v : OrbitLeaf A y} {p : M} (h : dist v.pt p ≤ B.ε) :
    dist v (B.through v p) ≤ B.r ∧ Reach g.symm U.θ B.r p (B.through v p).pt := by
  refine ⟨v.dist_le _ ?_,?_⟩
  · rw [B.through_pt h]
    exact (B.spec _ _ h).1
  · rw [B.through_pt h]
    exact (B.spec _ _ h).2

theorem through_continuous (v : OrbitLeaf A y) :
    ContinuousOn (B.through v) {p : M | dist v.pt p ≤ B.ε} := by
  let D := {p : M | dist v.pt p ≤ B.ε}
  have h : ContinuousOn (fun p => B.meet v.pt p) D :=
    B.continuous.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hp => hp)
  apply continuousOn_of_bounded (L := B.r + dist v (center A y))
  · exact h.congr fun _ hp => B.through_pt hp
  · intro p hp
    apply (dist_triangle _ v _).trans
    rw [dist_comm _ v]
    exact add_le_add (B.through_spec hp).1 le_rfl

theorem through_eq (hr : 4 * B.r ≤ A.γ) {v w : OrbitLeaf A y} {p : M}
    (hv : dist v.pt p ≤ B.ε) (hw : dist w.pt p ≤ B.ε) (h : dist v w ≤ B.r) :
    B.through v p = B.through w p := by
  have h₁ := B.through_spec hv
  have h₂ := B.through_spec hw
  have h₃ : B.r ≤ 2*B.r := by linarith [B.r_pos]
  have h₄ : dist v (B.through w p) ≤ 2*B.r :=
    (dist_triangle _ w _).trans (by linarith [h₂.1])
  apply OrbitLeaf.ext
  exact unique (A := A) (U := U) (by linarith : 2*(2*B.r) ≤ A.γ)
    ⟨(v.reach_dist _).mono A.nonneg (h₁.1.trans h₃),h₁.2.mono U.nonneg h₃⟩
    ⟨(v.reach_dist _).mono A.nonneg h₄,h₂.2.mono U.nonneg h₃⟩

variable [MetricSpace X] [ProperSpace X] {D : Set X}

theorem nearest (hc : IsClosed D) (hn : D.Nonempty) :
    ∃ a : X → X, (∀ z, a z ∈ D) ∧ ∀ p ∈ D, Tendsto a (𝓝 p) (𝓝[D] p) := by
  choose a ha he using hc.exists_infDist_eq_dist hn
  refine ⟨a,ha,fun p hp => tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall ha⟩⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [ball_mem_nhds p (half_pos hε)] with z hz
  apply (dist_triangle (a z) z p).trans_lt
  rw [dist_comm (a z),← he]
  linarith [infDist_le_dist_of_mem (x := z) hp,mem_ball.mp hz]

/-- A single extension agrees near each point of D with a fixed local
bracket. No regularity of a choice of nearest points is needed. -/
theorem germs (hr : 4 * B.r ≤ A.γ) (hc : IsClosed D) (hn : D.Nonempty)
    {p : X → M} (hp : Continuous p) {F : X → OrbitLeaf A y} (hF : ContinuousOn F D)
    (hs : ∀ z ∈ D, dist (F z).pt (p z) < B.ε) :
    ∃ G : X → OrbitLeaf A y, ∀ z ∈ D, G =ᶠ[𝓝 z] B.through (F z) ∘ p := by
  obtain ⟨a,_,ha⟩ := nearest hc hn
  refine ⟨fun z => B.through (F (a z)) (p z),fun z hz => ?_⟩
  have h : Tendsto (fun w => F (a w)) (𝓝 z) (𝓝 (F z)) := (hF z hz).tendsto.comp (ha z hz)
  have h₁ := ((continuous_pt.tendsto _).comp h).dist (hp.tendsto z)
  have h₂ := (tendsto_const_nhds (x := (F z).pt)).dist (hp.tendsto z)
  have h₃ := h.dist (tendsto_const_nhds (x := F z))
  filter_upwards [h₁.eventually_lt_const (hs z hz),h₂.eventually_lt_const (hs z hz),
    h₃.eventually_lt_const ((dist_self _).trans_lt B.r_pos)] with w hw hw' hw''
  exact B.through_eq hr hw.le hw'.le hw''.le

variable [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace (OrbitLeaf A y)] [BorelSpace (OrbitLeaf A y)]

/-- We can make the map Borel off the disk while preserving the full
germ of every local branch, including along the boundary. -/
theorem extend_on_closed (hr : 4 * B.r ≤ A.γ) (hc : IsClosed D) (hn : D.Nonempty)
    {p : X → M} (hp : Continuous p) {F : X → OrbitLeaf A y} (hF : ContinuousOn F D)
    {ε : ℝ} (he : ε < B.ε) (he' : ε ≤ B.r)
    (hs : ∀ z ∈ D, Reach g.symm U.θ ε (p z) (F z).pt) :
    ∃ G : X → OrbitLeaf A y, Measurable G ∧ EqOn G F D ∧
      ∀ z ∈ D, ContinuousAt G z ∧ ∀ᶠ w in 𝓝 z, Reach g.symm U.θ B.r (p w) (G w).pt := by
  classical
  have hd (z) (hz : z ∈ D) : dist (F z).pt (p z) < B.ε :=
    (dist_comm _ _).trans_lt ((hs z hz).lower.trans_lt he)
  obtain ⟨G,hG⟩ := B.germs hr hc hn hp hF hd
  let V := interior {z | ContinuousAt G z}
  have hV : D ⊆ V := by
    intro z hz
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [eventually_eventually_nhds.mpr (hG z hz),
      (continuous_const.dist hp).continuousAt.eventually_lt_const (hd z hz)] with w hw hw'
    have hc' := (B.through_continuous (F z)).continuousAt
      (show {u | dist (F z).pt u ≤ B.ε} ∈ 𝓝 (p w) from
        (continuous_const.dist continuous_id).continuousAt.eventually_lt_const hw' |>.mono
          fun _ h => h.le)
    change G =ᶠ[𝓝 w] B.through (F z) ∘ p at hw
    exact (hc'.comp hp.continuousAt).congr hw.symm
  have hcont : ContinuousOn G V := fun _ hz =>
    (show ContinuousAt G _ from interior_subset hz).continuousWithinAt
  let G' := V.piecewise G (fun _ => center A y)
  have heq (z) (hz : z ∈ D) : G' =ᶠ[𝓝 z] B.through (F z) ∘ p := by
    apply EventuallyEq.trans _ (hG z hz)
    filter_upwards [isOpen_interior.mem_nhds (hV hz)] with w hw
    exact piecewise_eq_of_mem _ _ _ hw
  refine ⟨G',hcont.measurable_piecewise continuousOn_const isOpen_interior.measurableSet,?_,?_⟩
  · intro z hz
    rw [(heq z hz).eq_of_nhds,comp_apply]
    apply OrbitLeaf.ext
    rw [B.through_pt (hd z hz).le]
    exact B.eq_of_reach (hd z hz).le ((Reach.refl _ _ _).mono A.nonneg B.r_pos.le)
      ((hs z hz).mono U.nonneg he')
  · intro z hz
    have he' : G =ᶠ[𝓝 z] G' := (hG z hz).trans (heq z hz).symm
    refine ⟨(show ContinuousAt G z from interior_subset (hV hz)).congr he',?_⟩
    filter_upwards [heq z hz,(continuous_const.dist hp).continuousAt.eventually_lt_const
      (hd z hz)] with w hw hw'
    rw [hw,comp_apply]
    exact (B.through_spec hw'.le).2

end OneSided.LocalRectangle
