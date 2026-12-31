module

public import OneSided.ProductCoverRadial
public import OneSided.Exclusion

/-!
# Quantitative continuation, from local tests alone

For every prefix, take the supremum of all distances over the whole
prefix and initial disk. A pair of times depending logarithmically on
this supremum and the arc length puts every track into the short
regime. The radial estimates then bound that same supremum. A finite
restart gives the entire arc and its endpoint, with estimate (7.2).
-/

@[expose] public section

open Function Filter Set Metric Topology
open OneSided.LiftedProduct
namespace OneSided.ProductCover

variable {M : Type} [MetricSpace M] [CompactSpace M] {g : M ≃ₜ M}
  {A : PathAtlas g} {U : PathAtlas g.symm} {y p : M}
  {d : ℕ} {D : ℕ → ℝ} {G : CoverCharts d D}

/-- An estimate on maps on a single choice of initial radius. -/
def Quantitative (A : PathAtlas g) (U : PathAtlas g.symm) (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ x y, Asymptotic g.symm y x →
    ∃ F : Endpoint A U x y r, ∀ z ∈ closedBall (OrbitLeaf.center A x) r,
      dist (F.map z) (OrbitLeaf.center A y) ≤ K * (1 + U.leafDist x y) ^ ε

theorem Quantitative.continuation {r : ℝ} (Q : Quantitative A U r) (hr : 0 < r) :
    Continuation A U := by
  obtain ⟨_,_,h⟩ := Q 1 zero_lt_one
  exact ⟨r,hr,fun x y hy => ⟨(h x y hy).choose⟩⟩

/-- The arc length used below can be chosen to equal the intrinsic
distance, including the case of equal endpoints. -/
theorem centerArc (U : PathAtlas g.symm) (h : Asymptotic g.symm p y) :
    ∃ c : CenterArc U y p, c.L = U.leafDist y p := by
  let o := OrbitLeaf.center U y
  let z : OrbitLeaf U y := ⟨p,h⟩
  obtain ⟨γ,hγ⟩ := (OrbitLeaf.segments U y).radial z o
  refine ⟨⟨dist o z,dist_nonneg,fun t => (γ t).pt,
    congrArg OrbitLeaf.pt hγ.start,congrArg OrbitLeaf.pt (hγ.stop le_rfl),fun s t => ?_⟩,rfl⟩
  exact ((γ s).reach_dist (γ t)).mono U.nonneg (by simpa using hγ.lip.dist_le_mul s t)

namespace Tests

variable (P : Tests A U G)

theorem uniform (hs : Subexp D) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ {y p : M} (c : CenterArc U y p) (T : ℝ), T ∈ Icc 0 c.L →
      ∀ h : SlideMap A y c.β, SlidePrefix A U y c.β P.r T h →
        ∀ t ∈ Icc 0 T, ∀ z ∈ closedBall (OrbitLeaf.center A y) P.r,
          dist (h t z) (OrbitLeaf.center A (c.β t)) ≤ K * (1 + c.L) ^ ε := by
  obtain ⟨C,hC,hd⟩ := G.diameter
  have hθ : 0 < max A.θ U.θ := lt_of_lt_of_le (by
    by_contra! he
    exact (not_lt_of_ge A.product) ((mul_nonpos_of_nonneg_of_nonpos
      (zero_le_one.trans A.H_ge) he).trans_lt zero_lt_one)) (le_max_left _ _)
  obtain ⟨a,b,c',htimes⟩ := short_track_times hθ (max_lt A.lt U.lt) G.H_ge
    P.rect.step_pos P.eta_pos (pow_pos G.A_pos 2)
  obtain ⟨K,hK,hgrowth⟩ := growth_bound G.lower hs d (a := a) (b := b) (c := c') hC hε
  refine ⟨K,hK,?_⟩
  intro y p c T hT h Q
  let V := {u : ℝ | ∃ t ∈ Icc 0 T, ∃ z ∈ closedBall (OrbitLeaf.center A y) P.r,
    u = dist (h t z) (OrbitLeaf.center A (c.β t))}
  have hb : BddAbove V := by
    obtain ⟨L,hL⟩ := Q.stable
    refine ⟨L,?_⟩
    rintro _ ⟨t,ht,z,hz,rfl⟩
    exact hL t ht z hz
  have h₀ : 0 ∈ V := by
    have ht := left_mem_Icc.mpr hT.1
    exact ⟨0,ht,_,mem_closedBall_self P.pos.le,by rw [Q.center _ ht,dist_self]⟩
  let X := 1 + sSup V
  have hx : 1 ≤ X := le_add_of_nonneg_right (le_csSup hb h₀)
  have bound (t) (ht : t ∈ Icc 0 T) (z) (hz : z ∈ closedBall (OrbitLeaf.center A y) P.r) :
      dist (h t z) (OrbitLeaf.center A (c.β t)) ≤ X :=
    (le_csSup hb (show dist (h t z) (OrbitLeaf.center A (c.β t)) ∈ V from ⟨t,ht,z,hz,rfl⟩)).trans
      (le_add_of_nonneg_left zero_le_one)
  obtain ⟨m,j,hm,hj,htime⟩ := htimes c.L X c.nonneg hx
  have hshort : P.Short T h j := by
    intro t ht z hz
    obtain ⟨Y,metric,v,hw,hbox,hcontract⟩ := Q.boxTrace P.rect (le_max_left _ _) (le_max_right _ _)
      P.growth P.one_le (m := m) (fun _ ht' _ hz' => (mul_le_mul_of_nonneg_left
        (bound _ ht' _ hz') (pow_nonneg hθ.le _)).trans hm) j ht hz
    let _ := metric
    have step := TrackChain.of_arclength Y v G.H_ge P.rect.step_pos P.boxes ht.1
      (ht.2.trans hT.2) hw hbox hcontract
    exact (step.bound hθ G.A_pos).trans_lt hj
  have main : X ≤ K * (1 + c.L) ^ ε := by
    apply hgrowth _ _ j c.nonneg hx htime
    apply add_le_add le_rfl
    apply csSup_le (show V.Nonempty from ⟨0,h₀⟩)
    rintro _ ⟨t,ht,z,hz,rfl⟩
    obtain ⟨u,hu,h'⟩ := P.profile Q hshort ht hz
    exact h'.trans (hd _ _ hu)
  exact fun _ ht _ hz => (bound _ ht _ hz).trans main

theorem complete (hs : Subexp D) (c : CenterArc U y p) :
    ∃ h : SlideMap A y c.β, SlidePrefix A U y c.β P.r c.L h := by
  obtain ⟨K,_,hK⟩ := P.uniform hs zero_lt_one
  have ht : Tendsto (fun n : ℕ => A.θ ^ n * (K * (1 + c.L) ^ (1 : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one A.nonneg A.lt).mul_const
      (K * (1 + c.L) ^ (1 : ℝ))
  obtain ⟨m,hm⟩ := (ht.eventually_lt_const P.rect.step_pos).exists
  have hH := pow_pos (zero_lt_one.trans_le U.H_ge) m
  apply finite_restart (P := fun T => ∃ h, SlidePrefix A U y c.β P.r T h)
    c.nonneg (div_pos P.rect.step_pos hH) (SlidePrefix.initial A U c.start P.r)
  rintro t ht' ⟨h,Q⟩ s hs' hst
  obtain ⟨h',Q',_⟩ := Q.extend P.rect le_rfl le_rfl P.pos.le ht'.1 hs'.1 (m := m)
    (fun _ hz => (mul_le_mul_of_nonneg_left
      (hK c t ht' h Q t ⟨ht'.1,le_rfl⟩ _ hz) (pow_nonneg A.nonneg _)).trans hm.le)
    ((le_div_iff₀ hH).mp hst)
  exact ⟨h',Q'⟩

theorem quantitative (hs : Subexp D) : Quantitative A U P.r := by
  intro ε hε
  obtain ⟨K,hK,h⟩ := P.uniform hs hε
  refine ⟨K,hK,?_⟩
  intro x v hv
  obtain ⟨c,hc⟩ := centerArc U hv
  obtain ⟨F,Q⟩ := P.complete hs c
  obtain ⟨L,hL⟩ := Q.unstable
  have ht := right_mem_Icc.mpr c.nonneg
  rw [← c.finish,show U.leafDist x (c.β c.L) = c.L by rw [c.finish,hc]]
  exact ⟨⟨F c.L,congrArg OrbitLeaf.pt (Q.center c.L ht),Q.continuous_slice ht,L,hL c.L ht⟩,
    h c _ ht F Q c.L ht⟩

include P in
theorem continuation (hs : Subexp D) : Continuation A U :=
  (P.quantitative hs).continuation P.pos

end Tests
end OneSided.ProductCover
