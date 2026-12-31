module

public import OneSided.PathIndependence
public import OneSided.RectangleGerms
public import Mathlib.Topology.Connected.PathConnected

/-!
# From a single admissible disk size to global transports

The continuation input concerns the endpoint of a map on one fixed
small closed disk.  No inverse map, compatibility between radii, or
continuity in the transverse variable is required.  Contraction and
pullback give maps on larger disks.  Comparing these maps on each
segment by expansivity proves they glue.  Applying the same comparison
to a composition supplies the inverse.
-/

@[expose] public section

open Function Filter Set Metric Topology
open scoped unitInterval
namespace OneSided.ProductCover

variable {M : Type} [MetricSpace M] [CompactSpace M] {g : M ≃ₜ M}
  {A : PathAtlas g} {U : PathAtlas g.symm} {x y z : M}

/-- All distances in this construction are intrinsic to the leaf. -/
theorem leafPathConnected (A : PathAtlas g) (x : M) :
    PathConnectedSpace (OrbitLeaf A x) where
  nonempty := ⟨OrbitLeaf.center A x⟩
  joined p q := by
    obtain ⟨γ,hγ,hp,hq,-⟩ := OrbitLeaf.segments A x p q
    exact ⟨⟨⟨γ,hγ⟩,hp,hq⟩⟩

/-- A segment confined to the closed ball with the first endpoint as center. -/
theorem segment (p q : OrbitLeaf A x) :
    ∃ γ : I → OrbitLeaf A x, Continuous γ ∧ γ 0 = p ∧ γ 1 = q ∧
      ∀ t, dist (γ t) p ≤ dist q p := by
  obtain ⟨γ,hγ,hp,hq,h⟩ := OrbitLeaf.segments A x p q
  refine ⟨γ,hγ,hp,hq,fun t => ?_⟩
  have ht := h 0 t t.2.1
  rw [hp] at ht
  rw [dist_comm (γ t) p,dist_comm q p]
  apply ht.trans
  exact mul_le_of_le_one_right dist_nonneg ((sub_le_self _ (show (0 : ℝ) ≤ ((0 : I) : ℝ) from le_rfl)).trans t.2.2)

/-- A local bound on the unstable distances of a family of tracks. -/
def Tracks {X : Type*} [TopologicalSpace X] (U : PathAtlas g.symm) (a b : X → M) : Prop :=
  ∀ z, ∃ L : ℝ, ∀ᶠ w in 𝓝 z, Reach g.symm U.θ L (a w) (b w)

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {a b c : X → M}

omit [CompactSpace M] in
theorem Tracks.point (h : Tracks U a b) (s : X) : Asymptotic g.symm (b s) (a s) := by
  obtain ⟨_,hL⟩ := h s
  exact U.asymptotic hL.self_of_nhds

omit [CompactSpace M] in
theorem Tracks.comp (h : Tracks U a b) {f : Y → X} (hf : Continuous f) :
    Tracks U (a ∘ f) (b ∘ f) := by
  intro z
  obtain ⟨L,hL⟩ := h (f z)
  exact ⟨L,(hf.tendsto z).eventually hL⟩

omit [CompactSpace M] in
theorem Tracks.symm (h : Tracks U a b) : Tracks U b a := by
  intro z
  obtain ⟨L,hL⟩ := h z
  exact ⟨L,hL.mono fun _ hw => hw.symm⟩

omit [CompactSpace M] in
theorem Tracks.trans (h : Tracks U a b) (k : Tracks U b c) : Tracks U a c := by
  intro z
  obtain ⟨L,hL⟩ := h z
  obtain ⟨K,hK⟩ := k z
  exact ⟨L+K,(hL.and hK).mono fun _ hw => hw.1.join hw.2 U.nonneg hw.1.nonneg hw.2.nonneg⟩

theorem bounds {F : X → OrbitLeaf A y} (hc : Continuous F)
    (h : Tracks U a (OrbitLeaf.pt ∘ F)) :
    TransportBounds g A.γ a (OrbitLeaf.pt ∘ F) := by
  apply TransportBounds.of_intrinsic A.radius_pos U.nonneg U.lt hc
  · intro u v n
    exact ((u.reach_dist v).estimate n).trans
      (mul_le_of_le_one_left dist_nonneg (pow_le_one₀ A.nonneg A.lt.le))
  intro s
  obtain ⟨K,hK⟩ := h s
  exact ⟨K,hK.mono fun _ hw n => hw.symm.estimate n⟩

/-- The endpoint conditions on the disk. The bound `L` is allowed to
depend on both endpoints, the disk, and the chosen transport. -/
structure Endpoint (A : PathAtlas g) (U : PathAtlas g.symm) (x y : M) (r : ℝ) where
  map : OrbitLeaf A x → OrbitLeaf A y
  center : (map (OrbitLeaf.center A x)).pt = y
  cont : ContinuousOn map (closedBall (OrbitLeaf.center A x) r)
  legs : ∃ L, ∀ p ∈ closedBall (OrbitLeaf.center A x) r,
    Reach g.symm U.θ L p.pt (map p).pt

/-- One radius for all start and end points. -/
def Continuation (A : PathAtlas g) (U : PathAtlas g.symm) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ x y, Asymptotic g.symm y x → Nonempty (Endpoint A U x y r)

namespace Endpoint

variable {r R : ℝ}

/-- A forward iterate places the requested disk inside the admissible disk. -/
theorem expand (h : Continuation A U) (hy : Asymptotic g.symm y x) (R : ℝ) :
    Nonempty (Endpoint A U x y R) := by
  obtain ⟨r,hr,H⟩ := h
  have ht : Tendsto (fun n : ℕ => A.θ ^ n * R) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one A.nonneg A.lt).mul_const R
  obtain ⟨n,hn⟩ := (ht.eventually_lt_const hr).exists
  obtain ⟨_,hu⟩ := U.finite hy
  obtain ⟨F⟩ := H (g^[n] x) (g^[n] y) (U.asymptotic (U.pull_reach n hu))
  let i := OrbitLeaf.iterate A x n
  let j := OrbitLeaf.iterate A y n
  have hcenter : i (OrbitLeaf.center A x) = OrbitLeaf.center A (g^[n] x) :=
    OrbitLeaf.ext (OrbitLeaf.iterate_pt _ _)
  have hi : MapsTo i (closedBall (OrbitLeaf.center A x) R)
      (closedBall (OrbitLeaf.center A (g^[n] x)) r) := by
    intro p hp
    rw [mem_closedBall,← hcenter]
    exact (OrbitLeaf.iterate_contract n p _).trans
      ((mul_le_mul_of_nonneg_left (mem_closedBall.mp hp) (pow_nonneg A.nonneg n)).trans hn.le)
  refine ⟨⟨j.symm ∘ F.map ∘ i,?_,j.symm.continuous.comp_continuousOn
    (F.cont.comp i.continuous.continuousOn hi),?_⟩⟩
  · rw [comp_apply,comp_apply,hcenter,show F.map _ = j (OrbitLeaf.center A y) from
      OrbitLeaf.ext (F.center.trans (OrbitLeaf.iterate_pt n (OrbitLeaf.center A y)).symm),
      j.symm_apply_apply]
    rfl
  obtain ⟨K,hK⟩ := F.legs
  refine ⟨U.θ ^ n * K,fun p hp => ?_⟩
  have hb := U.push_reach n (hK _ (hi hp))
  rw [show (i p).pt = g^[n] p.pt from OrbitLeaf.iterate_pt n p,
    (show LeftInverse (⇑g.symm) (⇑g) from g.left_inv).iterate n] at hb
  rw [comp_apply,comp_apply,show (j.symm (F.map (i p))).pt =
    g.symm^[n] (F.map (i p)).pt from OrbitLeaf.iterate_symm_pt n _]
  exact hb

/-- Restrict to a connected parameter space before applying expansivity. -/
theorem along (F : Endpoint A U x y r) {f : X → OrbitLeaf A x} (hf : Continuous f)
    (h : ∀ s, dist (f s) (OrbitLeaf.center A x) ≤ r) :
    TransportBounds g A.γ (OrbitLeaf.pt ∘ f) (OrbitLeaf.pt ∘ (F.map ∘ f)) := by
  apply bounds (U := U) (F.cont.comp_continuous hf (fun s => mem_closedBall.mpr (h s)))
  obtain ⟨K,hK⟩ := F.legs
  exact fun _ => ⟨K,Eventually.of_forall fun s => hK _ (mem_closedBall.mpr (h s))⟩

/-- No nestedness is assumed between the two chosen maps. -/
theorem agree (F : Endpoint A U x y r) (G : Endpoint A U x y R)
    (p : OrbitLeaf A x) (hr : dist p (OrbitLeaf.center A x) ≤ r)
    (hR : dist p (OrbitLeaf.center A x) ≤ R) : F.map p = G.map p := by
  obtain ⟨γ,hγ,h₀,h₁,h⟩ := segment (OrbitLeaf.center A x) p
  have e := transport_eq_of_agree A.toOrbitRates.expansive
    (F.along hγ (fun t => (h t).trans hr)) (G.along hγ (fun t => (h t).trans hR))
    (z := 0) (by simp only [comp_apply,h₀,F.center,G.center])
  exact OrbitLeaf.ext (by simpa only [comp_apply,h₁] using congrFun e 1)

end Endpoint

/-- Global transport without normalization. This formulation is stable
under composition and changes of origin on the same leaf. -/
structure Move (A : PathAtlas g) (U : PathAtlas g.symm) (x y : M) where
  map : OrbitLeaf A x → OrbitLeaf A y
  cont : Continuous map
  tracks : Tracks U OrbitLeaf.pt (OrbitLeaf.pt ∘ map)

namespace Move

/-- Pointwise choice on the disks gives a continuous global map since
near any given point one fixed disk works. -/
theorem exists_move (h : Continuation A U) (hy : Asymptotic g.symm y x) :
    ∃ F : Move A U x y, (F.map (OrbitLeaf.center A x)).pt = y := by
  classical
  let f (r : ℝ) := (Endpoint.expand h hy r).some
  let o := OrbitLeaf.center A x
  let F (p : OrbitLeaf A x) := (f (dist p o + 1)).map p
  have eq (p : OrbitLeaf A x) : F =ᶠ[𝓝 p] (f (dist p o + 1)).map := by
    filter_upwards [isOpen_ball.mem_nhds (show p ∈ ball o (dist p o + 1) from
      mem_ball.mpr (lt_add_one _))] with q hq
    exact Endpoint.agree _ _ q (le_of_lt (lt_add_one _)) (mem_ball.mp hq).le
  have cont : Continuous F := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    exact ((f (dist p o + 1)).cont.continuousAt
      (closedBall_mem_nhds_of_mem (mem_ball.mpr (lt_add_one _)))).congr (eq p).symm
  have tracks : Tracks U OrbitLeaf.pt (OrbitLeaf.pt ∘ F) := by
    intro p
    obtain ⟨K,hK⟩ := (f (dist p o + 1)).legs
    refine ⟨K,?_⟩
    filter_upwards [eq p,isOpen_ball.mem_nhds (show p ∈ ball o (dist p o + 1) from
      mem_ball.mpr (lt_add_one _))] with q he hq
    rw [comp_apply,he]
    exact hK _ (ball_subset_closedBall hq)
  exact ⟨⟨F,cont,tracks⟩,(f _).center⟩

theorem agree (F : Move A U x y) (G : Move A U x z)
    {p : OrbitLeaf A x} (hp : (F.map p).pt = (G.map p).pt) (q : OrbitLeaf A x) :
    (F.map q).pt = (G.map q).pt := by
  let _ := leafPathConnected A x
  exact congrFun (transport_eq_of_agree A.toOrbitRates.expansive
    (bounds F.cont F.tracks) (bounds G.cont G.tracks) (z := p) hp) q

def refl (A : PathAtlas g) (U : PathAtlas g.symm) (x : M) : Move A U x x where
  map := id
  cont := continuous_id
  tracks := fun _ => ⟨0,Eventually.of_forall fun _ => Reach.refl _ _ _⟩

def trans (F : Move A U x y) (G : Move A U y z) : Move A U x z where
  map := G.map ∘ F.map
  cont := G.cont.comp F.cont
  tracks := F.tracks.trans (G.tracks.comp F.cont)

def rebase (U : PathAtlas g.symm) (p : OrbitLeaf A x) : Move A U x p.pt where
  map q := ⟨q.pt,A.asymptotic (p.reach_dist q)⟩
  cont := (show Isometry (fun q : OrbitLeaf A x => (⟨q.pt,A.asymptotic (p.reach_dist q)⟩ :
      OrbitLeaf A p.pt)) from Isometry.of_dist_eq fun _ _ => rfl).continuous
  tracks := fun _ => ⟨0,Eventually.of_forall fun _ => Reach.refl _ _ _⟩

/-- Normalize at an arbitrary point, not necessarily the leaf's basepoint. -/
noncomputable def through (h : Continuation A U) (p : OrbitLeaf A x)
    (v : OrbitLeaf U p.pt) : Move A U x v.pt :=
  (rebase U p).trans (exists_move h v.stable).choose

theorem through_pt (h : Continuation A U) (p : OrbitLeaf A x) (v : OrbitLeaf U p.pt) :
    ((through h p v).map p).pt = v.pt :=
  (exists_move h v.stable).choose_spec

/-- Normalize the reverse at the image of the source origin. -/
noncomputable def reverse (h : Continuation A U) (F : Move A U x y) : Move A U y x :=
  let o := OrbitLeaf.center A x
  through h (F.map o) (⟨x,by
    obtain ⟨_,hL⟩ := F.tracks o
    exact U.asymptotic hL.self_of_nhds.symm⟩ : OrbitLeaf U (F.map o).pt)

theorem reverse_origin (h : Continuation A U) (F : Move A U x y) :
    (F.reverse h).map (F.map (OrbitLeaf.center A x)) = OrbitLeaf.center A x :=
  OrbitLeaf.ext (through_pt h _ _)

theorem reverse_left (h : Continuation A U) (F : Move A U x y) :
    LeftInverse (F.reverse h).map F.map :=
  fun q => OrbitLeaf.ext <| (F.trans (F.reverse h)).agree (refl A U x)
    (p := OrbitLeaf.center A x) (congrArg OrbitLeaf.pt (F.reverse_origin h)) q

theorem reverse_right (h : Continuation A U) (F : Move A U x y) :
    RightInverse (F.reverse h).map F.map :=
  fun q => OrbitLeaf.ext <| ((F.reverse h).trans F).agree (refl A U y)
    (p := F.map (OrbitLeaf.center A x))
    (congrArg (fun v => (F.map v).pt) (F.reverse_origin h)) q

noncomputable def homeo (h : Continuation A U) (F : Move A U x y) :
    OrbitLeaf A x ≃ₜ OrbitLeaf A y where
  toFun := F.map
  invFun := (F.reverse h).map
  left_inv := F.reverse_left h
  right_inv := F.reverse_right h
  continuous_toFun := F.cont
  continuous_invFun := (F.reverse h).cont

end Move
end OneSided.ProductCover
