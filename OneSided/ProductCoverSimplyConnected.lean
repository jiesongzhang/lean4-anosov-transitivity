module

public import OneSided.ProductCoverProjection
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Geometry.Manifold.ChartedSpace
public import Mathlib.Analysis.Convex.Contractible

/-!
# Simple connectivity of the intrinsic leaves

Contract a loop far enough into the interior of a simply connected
ambient chart. Project a null homotopy back to the local plaque,
then undo the iterate. The projection exists in both directions by
local product structure. This uses no global exponential parametrization
of either leaf.
-/

@[expose] public section
open Function Filter Set Metric Topology
open scoped unitInterval

namespace OneSided.ProductCover

variable {M : Type} [MetricSpace M] {g : M ≃ₜ M} {A : PathAtlas g} {U : PathAtlas g.symm}

/-- The only ambient local topology used in the proof of simple connectivity. -/
def SimplyConnectedBasis (M : Type) [MetricSpace M] : Prop :=
  ∀ q : M, ∀ r : ℝ, 0 < r → ∃ V : Set M,
    IsOpen V ∧ q ∈ V ∧ V ⊆ ball q r ∧ IsSimplyConnected V

theorem basis_of_charts (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E M] : SimplyConnectedBasis M := by
  intro q r hr
  let e := chartAt E q
  have hq : q ∈ e.source := mem_chart_source E q
  have hq' : e q ∈ e.symm.source := e.map_source hq
  have hn : e.symm ⁻¹' ball q r ∈ 𝓝 (e q) := (e.symm.continuousAt hq')
    (by rw [e.left_inv hq]; exact ball_mem_nhds _ hr)
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (e.symm.open_source.mem_nhds hq') hn)
  have hδ' : ball (e q) δ ⊆ e.symm.source := hsub.trans inter_subset_left
  refine ⟨e.symm '' ball (e q) δ,e.symm.isOpen_image_of_subset_source isOpen_ball hδ',
    ⟨_,mem_ball_self hδ,e.left_inv hq⟩,image_subset_iff.mpr (hsub.trans inter_subset_right),?_⟩
  let _ := (convex_ball (e q) δ).contractibleSpace (nonempty_ball.mpr hδ)
  let f := e.symm.homeomorphOfImageSubsetSource hδ' rfl
  let _ := f.symm.contractibleSpace
  exact (inferInstance : SimplyConnectedSpace (e.symm '' ball (e q) δ))

variable [CompactSpace M]

/-- Uniform room for contracting a small loop without leaving the
domain of the local plaque projection. -/
theorem room (hb : SimplyConnectedBasis M) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q : M, ∃ V : Set M, ball q δ ⊆ V ∧ V ⊆ ball q ε ∧
      IsSimplyConnected V := by
  choose V ho hm hs hc using fun q => hb q _ (half_pos he)
  obtain ⟨δ,hδ,hcover⟩ := lebesgue_number_lemma_of_metric isCompact_univ ho
    (fun q _ => mem_iUnion.mpr ⟨q,hm q⟩)
  refine ⟨δ,hδ,fun q => ?_⟩
  obtain ⟨i,hi⟩ := hcover q trivial
  refine ⟨V i,hi,fun w hw => ?_,hc i⟩
  exact mem_ball.mpr ((dist_triangle_right w q i).trans_lt
    ((add_lt_add (mem_ball.mp (hs i hw)) (mem_ball.mp (hs i (hi (mem_ball_self hδ))))).trans_eq
      (add_halves _)))

/-- A local retraction fixes only the nearby part of the intrinsic leaf.
Far-away sheets may still meet the ambient ball. -/
structure Retraction (A : PathAtlas g) where
  ε : ℝ
  r : ℝ
  pos : 0 < ε
  r_pos : 0 < r
  map : ∀ {x}, OrbitLeaf A x → M → OrbitLeaf A x
  cont : ∀ {x} (p : OrbitLeaf A x), ContinuousOn (map p) (ball p.pt ε)
  fixes : ∀ {x} (p q : OrbitLeaf A x), dist q p < r → map p q.pt = q

noncomputable def stableRetraction (B : LocalRectangle A U) : Retraction A where
  ε := B.ε
  r := B.stepSize
  pos := B.pos
  r_pos := B.step_pos
  map := B.through
  cont p := (B.through_continuous p).mono (fun _ hw =>
    (dist_comm _ _).le.trans (mem_ball.mp hw).le)
  fixes p q h := by
    have hd : dist p.pt q.pt ≤ B.ε :=
      (p.ambient_le q).trans ((dist_comm _ _).le.trans (h.le.trans
        (by linarith only [B.step_pos,B.step_twice])))
    apply OrbitLeaf.ext
    rw [B.through_pt hd]
    exact B.eq_of_reach hd ((p.reach_dist q).mono A.nonneg
      ((dist_comm _ _).le.trans (h.le.trans B.step_le))) ((Reach.refl _ _ _).mono U.nonneg B.r_pos.le)

noncomputable def unstableRetraction (B : LocalRectangle A U) : Retraction U where
  ε := B.ε
  r := B.stepSize
  pos := B.pos
  r_pos := B.step_pos
  map := cross B
  cont p := (cross_continuous B p).mono (fun _ hw => (mem_ball.mp hw).le)
  fixes p q h := by
    have hd : dist q.pt p.pt ≤ B.ε :=
      (q.ambient_le p).trans (h.le.trans (by linarith only [B.step_pos,B.step_twice]))
    apply OrbitLeaf.ext
    rw [cross_pt B p hd]
    exact B.eq_of_reach hd ((Reach.refl _ _ _).mono A.nonneg B.r_pos.le)
      ((p.reach_dist q).mono U.nonneg ((dist_comm _ _).le.trans (h.le.trans B.step_le)))

/-- The forward iterate contracts the entire compact loop at once. -/
theorem shrink_loop {x : M} {p : OrbitLeaf A x} (γ : Path p p) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, ∀ t : I, dist (OrbitLeaf.iterate A x n (γ t)) (OrbitLeaf.iterate A x n p) < δ := by
  obtain ⟨s,-,hs⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (γ.continuous.dist (continuous_const (y := p))).continuousOn
  have ht : Tendsto (fun n : ℕ => A.θ ^ n * dist (γ s) p) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one A.nonneg A.lt).mul_const (dist (γ s) p)
  obtain ⟨n,hn⟩ := (ht.eventually_lt_const hδ).exists
  exact ⟨n,fun t => (OrbitLeaf.iterate_contract n _ _).trans_lt <|
    (mul_le_mul_of_nonneg_left (hs (mem_univ t)) (pow_nonneg A.nonneg n)).trans_lt hn⟩

theorem Retraction.simplyConnected (R : Retraction A) (hb : SimplyConnectedBasis M) (x : M) :
    SimplyConnectedSpace (OrbitLeaf A x) := by
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨leafPathConnected A x,?_⟩
  intro p γ
  obtain ⟨δ,hδ,hroom⟩ := room hb R.pos
  obtain ⟨n,hn⟩ := shrink_loop γ (lt_min hδ R.r_pos)
  let e := OrbitLeaf.iterate A x n
  let q := e p
  let η := γ.map (OrbitLeaf.continuous_pt.comp e.continuous)
  obtain ⟨V,hV,hV',hc⟩ := hroom q.pt
  have hm (t : I) : η t ∈ V :=
    hV (mem_ball.mpr ((e (γ t)).ambient_le q |>.trans_lt (lt_min_iff.mp (hn t)).1))
  obtain ⟨H,hH⟩ := (isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mp hc).2 q.pt η hm
  have hfix (t : I) : e.symm (R.map q (η t)) = γ t :=
    (congrArg e.symm (R.fixes q (e (γ t)) (lt_min_iff.mp (hn t)).2)).trans
      (e.symm_apply_apply _)
  have hbase : e.symm (R.map q q.pt) = p :=
    (congrArg e.symm (R.fixes q q ((dist_self _).trans_lt R.r_pos))).trans
      (e.symm_apply_apply _)
  refine ⟨{ toFun := fun t => e.symm (R.map q (H t))
            continuous_toFun := e.symm.continuous.comp
              ((R.cont q).comp_continuous H.continuous (fun t => hV' (hH t)))
            map_zero_left := ?_
            map_one_left := ?_
            prop' := ?_ }⟩
  · intro t
    rw [H.apply_zero]
    exact hfix t
  · intro t
    simpa using hbase
  intro t s hs
  rcases hs with rfl | hs
  · simpa using hbase
  rw [mem_singleton_iff] at hs
  subst s
  simpa using hbase

/-- Pairing the two component homotopies gives a null homotopy in
the product. -/
theorem simplyConnected_prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (hx : SimplyConnectedSpace X) (hy : SimplyConnectedSpace Y) :
    SimplyConnectedSpace (X × Y) := by
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨inferInstance,?_⟩
  intro p γ
  obtain ⟨H⟩ := (simply_connected_iff_loops_nullhomotopic.mp hx).2 p.1 (γ.map continuous_fst)
  obtain ⟨K⟩ := (simply_connected_iff_loops_nullhomotopic.mp hy).2 p.2 (γ.map continuous_snd)
  exact ⟨{ toFun := fun t => (H t,K t)
           continuous_toFun := H.continuous.prodMk K.continuous
           map_zero_left := by simp
           map_one_left := by simp
           prop' := by simp }⟩

theorem planeSimplyConnected (hb : SimplyConnectedBasis M) (B : LocalRectangle A U) (x : M) :
    SimplyConnectedSpace (Plane A U x) :=
  simplyConnected_prod ((stableRetraction B).simplyConnected hb x)
    ((unstableRetraction B).simplyConnected hb x)

end OneSided.ProductCover
