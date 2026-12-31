module

public import OneSided.ProductCoverSlices
public import OneSided.ProductCoverSections

/-!
# The product covering of Lemma 7.1

Construct inverse sections by lifting each axis with its own intrinsic
slice homeomorphism. Two nested choices of a local rectangle are used:
the smaller rectangle supplies short axes for *all* points of a uniform
ambient ball, while the larger one recovers their common fourth vertex.
-/

@[expose] public section

open Function Filter Set Metric Topology
namespace OneSided.ProductCover

variable {M : Type} [MetricSpace M] [CompactSpace M] {g : M ≃ₜ M}
  {A : PathAtlas g} {U : PathAtlas g.symm} {x : M}

/-- Source of the product covering, with the product of the intrinsic
topologies. Its metric here is used only to describe this topology. -/
abbrev Plane (A : PathAtlas g) (U : PathAtlas g.symm) (x : M) :=
  OrbitLeaf A x × OrbitLeaf U x

theorem leafBall_pathConnected (s : OrbitLeaf A x) (r : ℝ) (hr : 0 < r) :
    IsPathConnected (ball s r) := by
  refine ⟨s,mem_ball_self hr,fun q hq => ?_⟩
  obtain ⟨γ,hγ,h₀,h₁,hd⟩ := segment s q
  exact ⟨⟨⟨γ,hγ⟩,h₀,h₁⟩, fun t => mem_ball.mpr ((hd t).trans_lt (mem_ball.mp hq))⟩

theorem planeBall_preconnected (e : Plane A U x) (r : ℝ) (hr : 0 < r) :
    IsPreconnected (ball e r) := by
  obtain ⟨s,v⟩ := e
  rw [← ball_prod_same]
  exact ((leafBall_pathConnected s r hr).prod (leafBall_pathConnected v r hr)).isConnected.isPreconnected

namespace Continuation

variable (h : Continuation A U)

/-- The stable slice, normalized at the basepoint. -/
noncomputable def horizontal (v : OrbitLeaf U x) : OrbitLeaf A x ≃ₜ OrbitLeaf A v.pt :=
  (Move.through h (OrbitLeaf.center A x) v).homeo h

/-- The transverse slice is independent of the rectangle used to prove
its continuity. Its inverse exchanges the two stable starting points. -/
noncomputable def upright (B : LocalRectangle A U) (s : OrbitLeaf A x) :
    OrbitLeaf U x ≃ₜ OrbitLeaf U s.pt :=
  h.vertical B (OrbitLeaf.center A x) s

/-- The projection in the manuscript. -/
noncomputable def project (x : M) (e : Plane A U x) : M :=
  (h.horizontal e.2 e.1).pt

theorem project_vertical (B : LocalRectangle A U) (s : OrbitLeaf A x) (v : OrbitLeaf U x) :
    h.project x (s,v) = (h.upright B s v).pt := rfl

theorem project_center (v : OrbitLeaf U x) :
    h.project x (OrbitLeaf.center A x,v) = v.pt :=
  Move.through_pt h _ _

theorem project_base (s : OrbitLeaf A x) :
    h.project x (s,OrbitLeaf.center U x) = s.pt :=
  (Move.through h (OrbitLeaf.center A x) (OrbitLeaf.center U x)).agree
    (Move.refl A U x) (p := OrbitLeaf.center A x) (h.project_center _) s

/-- The rectangle identity, retaining both intrinsic leg bounds. -/
theorem rectangle (B : LocalRectangle A U) (e w : Plane A U x)
    (hs : dist (h.horizontal e.2 w.1) (h.horizontal e.2 e.1) ≤ B.stepSize)
    (hu : dist (h.upright B e.1 w.2) (h.upright B e.1 e.2) ≤ B.stepSize) :
    let s := h.project x (w.1,e.2)
    let v := h.project x (e.1,w.2)
    h.project x w = B.meet v s ∧ dist v s ≤ B.ε ∧
      Reach g A.θ B.r v (h.project x w) ∧ Reach g.symm U.θ B.r s (h.project x w) := by
  have hv := ((h.upright B e.1 e.2).reach_dist (h.upright B e.1 w.2)).mono U.nonneg
    ((dist_comm _ _).le.trans hu)
  have he : h.project x w = B.meet (h.project x (e.1,w.2)) (h.project x (w.1,e.2)) :=
    (Move.through h (OrbitLeaf.center A x) e.2).corner
      (Move.through h (OrbitLeaf.center A x) w.2) h B e.1 w.1 hs hv
  have hd : dist (h.project x (e.1,w.2)) (h.project x (w.1,e.2)) ≤ B.ε :=
    (dist_triangle _ (h.project x e) _).trans
      ((add_le_add hv.symm.lower ((h.horizontal e.2 e.1).ambient_le _ |>.trans
        ((dist_comm _ _).le.trans hs))).trans ((two_mul _).symm.trans_le B.step_twice))
  refine ⟨he,hd,?_⟩
  rw [he]
  exact B.spec _ _ hd

theorem sides (B : LocalRectangle A U) (e : Plane A U x) :
    ∀ᶠ w in 𝓝 e, dist (h.horizontal e.2 w.1) (h.horizontal e.2 e.1) ≤ B.stepSize ∧
      dist (h.upright B e.1 w.2) (h.upright B e.1 e.2) ≤ B.stepSize := by
  have hs : ContinuousAt (fun w : Plane A U x => h.horizontal e.2 w.1) e :=
    ((h.horizontal e.2).continuous.comp continuous_fst).continuousAt
  have hu : ContinuousAt (fun w : Plane A U x => h.upright B e.1 w.2) e :=
    ((h.upright B e.1).continuous.comp continuous_snd).continuousAt
  filter_upwards [hs (ball_mem_nhds _ B.step_pos),hu (ball_mem_nhds _ B.step_pos)] with w a b
  exact ⟨(mem_ball.mp a).le,(mem_ball.mp b).le⟩

/-- Joint continuity is deduced locally and does not require any joint
regularity of the original disk maps. -/
theorem continuous_project (B : LocalRectangle A U) (x : M) : Continuous (h.project x) := by
  apply continuous_iff_continuousAt.mpr
  intro e
  let f (w : Plane A U x) := (h.project x (e.1,w.2),h.project x (w.1,e.2))
  have hf : Continuous f :=
    (OrbitLeaf.continuous_pt.comp ((h.upright B e.1).continuous.comp continuous_snd)).prodMk
      (OrbitLeaf.continuous_pt.comp ((h.horizontal e.2).continuous.comp continuous_fst))
  have hD : {p : M × M | dist p.1 p.2 ≤ B.ε} ∈ 𝓝 (f e) := by
    have hzero : dist (f e).1 (f e).2 < B.ε := (dist_self _).trans_lt B.pos
    exact ((continuous_fst.dist continuous_snd).continuousAt.eventually_lt_const hzero).mono
      (fun _ hy => hy.le)
  apply ((B.continuous.continuousAt hD).comp hf.continuousAt).congr
  filter_upwards [h.sides B e] with w hw
  exact (h.rectangle B e w hw.1 hw.2).1.symm

/-- The inverse section is defined in the two fixed axes through a
single lift. It is total, with properties required only on its box. -/
noncomputable def lift (B D : LocalRectangle A U) (e : Plane A U x) (y : M) : Plane A U x :=
  ((h.horizontal e.2).symm (D.through (h.horizontal e.2 e.1) y),
    (h.upright B e.1).symm (cross D (h.upright B e.1 e.2) y))

theorem continuous_lift (B D : LocalRectangle A U) (e : Plane A U x) :
    ContinuousOn (h.lift B D e) (ball (h.project x e) D.ε) := by
  refine ContinuousOn.prodMk ((h.horizontal e.2).symm.continuous.comp_continuousOn
    ((D.through_continuous (h.horizontal e.2 e.1)).mono ?_))
    ((h.upright B e.1).symm.continuous.comp_continuousOn
      ((cross_continuous D (h.upright B e.1 e.2)).mono ?_))
  · exact fun _ hy => (dist_comm _ _).le.trans (mem_ball.mp hy).le
  · exact fun _ hy => (mem_ball.mp hy).le

theorem lift_right (B D : LocalRectangle A U) (hd : D.r ≤ B.stepSize)
    (e : Plane A U x) (y : M) (hy : y ∈ ball (h.project x e) D.ε) :
    h.project x (h.lift B D e y) = y := by
  have ha := (mem_ball.mp hy).le
  have hb := (dist_comm _ _).le.trans ha
  have es : h.horizontal e.2 (h.lift B D e y).1 = D.through (h.horizontal e.2 e.1) y :=
    (h.horizontal e.2).apply_symm_apply _
  have eu : h.upright B e.1 (h.lift B D e y).2 = cross D (h.upright B e.1 e.2) y :=
    (h.upright B e.1).apply_symm_apply _
  have hs : h.project x ((h.lift B D e y).1,e.2) = D.meet (h.project x e) y :=
    (congrArg OrbitLeaf.pt es).trans (D.through_pt hb)
  have hu : h.project x (e.1,(h.lift B D e y).2) = D.meet y (h.project x e) :=
    (congrArg OrbitLeaf.pt eu).trans (cross_pt D _ ha)
  have H := h.rectangle B e (h.lift B D e y)
    (by rw [es,dist_comm]; exact (D.through_spec hb).1.trans hd)
    (by
      apply OrbitLeaf.dist_le
      change Reach g.symm U.θ B.stepSize (h.project x (e.1,(h.lift B D e y).2)) (h.project x e)
      rw [hu]
      exact (D.spec _ _ ha).2.symm.mono U.nonneg hd)
  refine H.1.trans (B.eq_of_reach H.2.1 ?_ ?_)
  · rw [hu]
    exact (D.spec _ _ ha).1.symm.mono A.nonneg (hd.trans B.step_le)
  · rw [hs]
    exact (D.spec _ _ hb).2.symm.mono U.nonneg (hd.trans B.step_le)

theorem lift_left (B D : LocalRectangle A U) (e : Plane A U x) :
    ∀ᶠ w in 𝓝 e, h.lift B D e (h.project x w) = w := by
  filter_upwards [h.sides D e,(h.continuous_project B x).continuousAt
    (ball_mem_nhds (h.project x e) D.pos)] with w hw hy
  have H := h.rectangle D e w hw.1 hw.2
  have ha := (mem_ball.mp hy).le
  have hb := (dist_comm _ _).le.trans ha
  apply Prod.ext
  · apply (h.horizontal e.2).injective
    change h.horizontal e.2 ((h.horizontal e.2).symm _) = _
    rw [Homeomorph.apply_symm_apply]
    apply OrbitLeaf.ext
    rw [D.through_pt hb]
    exact D.eq_of_reach hb
      (((h.horizontal e.2 e.1).reach_dist (h.horizontal e.2 w.1)).mono A.nonneg
        (((dist_comm _ _).le.trans hw.1).trans D.step_le)) H.2.2.2.symm
  · apply (h.upright B e.1).injective
    change h.upright B e.1 ((h.upright B e.1).symm _) = _
    rw [Homeomorph.apply_symm_apply]
    apply OrbitLeaf.ext
    rw [cross_pt D _ ha]
    exact D.eq_of_reach ha H.2.2.1.symm
      (((h.upright D e.1 e.2).reach_dist (h.upright D e.1 w.2)).mono U.nonneg
        (((dist_comm _ _).le.trans hw.2).trans D.step_le))

noncomputable def sections (B D : LocalRectangle A U) (hd : D.r ≤ B.stepSize) (x : M) :
    Sections (h.project x) where
  cont := h.continuous_project B x
  radius := D.ε
  pos := D.pos
  lift := h.lift B D
  continuous := h.continuous_lift B D
  right := h.lift_right B D hd
  left := h.lift_left B D

/-- The projection is an actual surjective covering. The intrinsic
topologies are essential in both the slice and the covering conclusions. -/
theorem covering [PreconnectedSpace M] (hs : Dynamics.HasTwoSidedShadowing g) (x : M) :
    Surjective (h.project x) ∧ IsCoveringMap (h.project x) := by
  obtain ⟨B,-⟩ := LocalRectangle.exists_small A U hs zero_lt_one
  obtain ⟨D,hD⟩ := LocalRectangle.exists_small A U hs B.step_pos
  let S := h.sections B D hD.le x
  let _ : Nonempty (Plane A U x) := ⟨OrbitLeaf.center A x,OrbitLeaf.center U x⟩
  exact ⟨S.onto,S.covering planeBall_preconnected⟩

end Continuation
end OneSided.ProductCover
