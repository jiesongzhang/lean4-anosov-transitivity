module

public import OneSided.ProductCoverTransport

/-!
# Local rectangles and the second family of slice homeomorphisms

A pair of global transports determine the same local rectangle as the
bracket whenever the two initial sides are short. To compare them, use
a segment in the *image* leaf and compose with the inverse of the first
transport. The identity gives transverse continuity, propagated by an
open-and-closed argument on the stable leaf. In particular no continuous
dependence of the initial choices on the two centers is assumed.
-/

@[expose] public section

open Function Filter Set Metric Topology
namespace OneSided.ProductCover

variable {M : Type} [MetricSpace M] [CompactSpace M] {g : M ≃ₜ M}
  {A : PathAtlas g} {U : PathAtlas g.symm} {x y z : M}

/-- The fourth vertex belongs to the correct local sheets in both
directions even when the two *global* leaves meet many times. -/
theorem Move.corner (F : Move A U x y) (G : Move A U x z) (h : Continuation A U)
    (B : LocalRectangle A U) (p q : OrbitLeaf A x)
    (hs : dist (F.map q) (F.map p) ≤ B.stepSize)
    (hu : Reach g.symm U.θ B.stepSize (F.map p).pt (G.map p).pt) :
    (G.map q).pt = B.meet (G.map p).pt (F.map q).pt := by
  obtain ⟨γ,hγ,h₀,h₁,hγ'⟩ := segment (F.map p) (F.map q)
  let T := (F.reverse h).trans G
  let a := OrbitLeaf.pt ∘ γ
  have small (t) : dist (G.map p).pt (a t) ≤ B.ε :=
    (dist_triangle _ (F.map p).pt _).trans
      ((add_le_add hu.symm.lower ((OrbitLeaf.ambient_le _ _).trans
        ((dist_comm _ _).le.trans ((hγ' t).trans hs)))).trans
          ((two_mul _).symm.trans_le B.step_twice))
  let b := B.through (G.map p) ∘ a
  have hc : Continuous b :=
    (B.through_continuous (G.map p)).comp_continuous (OrbitLeaf.continuous_pt.comp hγ) small
  have hb : Tracks U a (OrbitLeaf.pt ∘ b) :=
    fun _ => ⟨B.r,Eventually.of_forall fun t => (B.through_spec (small t)).2⟩
  have hid (w : OrbitLeaf A x) : T.map (F.map w) = G.map w :=
    congrArg G.map (F.reverse_left h w)
  have he : (T.map (γ 0)).pt = (b 0).pt := by
    change _ = (B.through (G.map p) (a 0)).pt
    rw [B.through_pt (small 0),h₀,hid]
    exact (B.eq_of_reach (small 0)
      ((Reach.refl _ _ _).mono A.nonneg B.r_pos.le)
      (by simpa only [a,comp_apply,h₀] using hu.mono U.nonneg B.step_le)).symm
  have e := transport_eq_of_agree A.toOrbitRates.expansive
    (bounds (T.cont.comp hγ) (T.tracks.comp hγ)) (bounds hc hb) (z := 0) he
  have ht : (T.map (γ 1)).pt = (B.through (G.map p) (a 1)).pt := congrFun e 1
  rw [B.through_pt (small 1),h₁,hid] at ht
  simpa only [a,comp_apply,h₁] using ht

/-- The second local coordinate, valued in the intrinsic unstable leaf. -/
noncomputable def cross (B : LocalRectangle A U) (v : OrbitLeaf U x) (p : M) :
    OrbitLeaf U x :=
  if h : dist p v.pt ≤ B.ε then v.fromPoint (B.meet p v.pt) ⟨_,(B.spec _ _ h).2⟩ else v

omit [CompactSpace M] in
theorem cross_pt (B : LocalRectangle A U) (v : OrbitLeaf U x) {p : M}
    (h : dist p v.pt ≤ B.ε) : (cross B v p).pt = B.meet p v.pt := by
  rw [cross,dite_eq_left h]
  rfl

theorem cross_continuous (B : LocalRectangle A U) (v : OrbitLeaf U x) :
    ContinuousOn (cross B v) {p : M | dist p v.pt ≤ B.ε} := by
  apply OrbitLeaf.continuousOn_of_bounded (L := B.r + dist v (OrbitLeaf.center U x))
  · have hc : ContinuousOn (fun p => B.meet p v.pt) {p : M | dist p v.pt ≤ B.ε} :=
      B.continuous.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ hp => hp)
    exact hc.congr fun _ hp => cross_pt B v hp
  · intro p hp
    apply (dist_triangle _ v _).trans
    rw [dist_comm _ v]
    refine add_le_add (OrbitLeaf.dist_le _ _ ?_) le_rfl
    rw [cross_pt B v hp]
    exact (B.spec _ _ hp).2

namespace Continuation

variable (h : Continuation A U)

/-- The map in the unstable variable defined by following a whole
stable transport through the given point. -/
noncomputable def slide (s : OrbitLeaf A x) (v : OrbitLeaf U s.pt)
    (z : OrbitLeaf A x) : OrbitLeaf U z.pt :=
  ⟨((Move.through h s v).map z).pt,(Move.through h s v).tracks.point z⟩

theorem slide_self (s : OrbitLeaf A x) (v : OrbitLeaf U s.pt) :
    h.slide s v s = v :=
  OrbitLeaf.ext (Move.through_pt h _ _)

theorem slide_bounds (s : OrbitLeaf A x) (v : OrbitLeaf U s.pt) :
    TransportBounds g A.γ OrbitLeaf.pt (fun z => (h.slide s v z).pt) :=
  bounds (Move.through h s v).cont (Move.through h s v).tracks

/-- Continuity in the transverse parameter propagates across one
horizontal step. The step size is measured in the transported leaf. -/
theorem slide_step (B : LocalRectangle A U) (s : OrbitLeaf A x) (v : OrbitLeaf U s.pt)
    (p q : OrbitLeaf A x)
    (hs : dist ((Move.through h s v).map q) ((Move.through h s v).map p) ≤ B.stepSize)
    (hc : ContinuousAt (fun w => h.slide s w p) v) :
    ContinuousAt (fun w => h.slide s w q) v := by
  let F := Move.through h s v
  have hs' : dist (h.slide s v p).pt (h.slide s v q).pt < B.ε :=
    ((F.map p).ambient_le _).trans_lt ((dist_comm _ _).trans_lt
      (hs.trans_lt (by linarith only [B.step_pos,B.step_twice])))
  have hcross := (cross_continuous B (h.slide s v q)).continuousAt
    (closedBall_mem_nhds_of_mem (mem_ball.mpr hs'))
  have hcomp : ContinuousAt (fun w => cross B (h.slide s v q) (h.slide s w p).pt) v :=
    hcross.comp (f := fun w => (h.slide s w p).pt)
      (OrbitLeaf.continuous_pt.continuousAt.comp (f := fun w => h.slide s w p) hc)
  apply hcomp.congr
  filter_upwards [hc (ball_mem_nhds _ B.step_pos)] with w hw
  have hu := (h.slide s v p).reach_dist (h.slide s w p)
  have hu' := hu.mono U.nonneg ((dist_comm _ _).le.trans (mem_ball.mp hw).le)
  apply OrbitLeaf.ext
  have ht : dist (h.slide s w p).pt (h.slide s v q).pt ≤ B.ε :=
    (dist_triangle _ (h.slide s v p).pt _).trans
      ((add_le_add hu'.symm.lower ((F.map p).ambient_le _ |>.trans
        ((dist_comm _ _).le.trans hs))).trans ((two_mul _).symm.trans_le B.step_twice))
  rw [cross_pt B _ ht]
  exact (F.corner (Move.through h s w) h B p q hs hu').symm

/-- At the anchor the slice is the identity. The one-step estimate
makes the set of good points both open and closed. -/
theorem slide_continuous (B : LocalRectangle A U) (s z : OrbitLeaf A x) :
    Continuous (fun v => h.slide s v z) := by
  let _ := leafPathConnected A x
  apply continuous_iff_continuousAt.mpr
  intro v
  let F := Move.through h s v
  let P := {p : OrbitLeaf A x | ContinuousAt (fun w => h.slide s w p) v}
  have hop : IsOpen P := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    filter_upwards [F.cont.continuousAt (ball_mem_nhds (F.map p) B.step_pos)] with q hq
    exact h.slide_step B s v p q (mem_ball.mp hq).le hp
  have hcl : IsOpen Pᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro p hp
    filter_upwards [F.cont.continuousAt (ball_mem_nhds (F.map p) B.step_pos)] with q hq
    exact fun hq' => hp (h.slide_step B s v q p
      ((dist_comm _ _).le.trans (mem_ball.mp hq).le) hq')
  have hs : s ∈ P := by
    change ContinuousAt (fun w => h.slide s w s) v
    simp only [h.slide_self]
    exact continuousAt_id
  exact show z ∈ P by rw [IsClopen.eq_univ ⟨isOpen_compl_iff.mp hcl,hop⟩ ⟨s,hs⟩]; trivial

/-- Both directions have now been proved continuous. -/
noncomputable def vertical (B : LocalRectangle A U) (s z : OrbitLeaf A x) :
    OrbitLeaf U s.pt ≃ₜ OrbitLeaf U z.pt := by
  let _ := leafPathConnected A x
  exact transportSliceHomeomorph (base := OrbitLeaf.pt)
    (incl := fun _ => OrbitLeaf.pt) h.slide A.toOrbitRates.expansive
    (fun _ _ _ he => OrbitLeaf.ext he) h.slide_bounds h.slide_self (h.slide_continuous B) s z

end Continuation
end OneSided.ProductCover
