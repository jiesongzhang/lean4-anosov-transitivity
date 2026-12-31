module

public import OneSided.FrameGerms
public import OneSided.BlockDifferential
public import OneSided.HausdorffDisks

/-!
# Centered partial charts on intrinsic orbit leaves

A uniform ambient metric estimate on stable graphs transfers to the
intrinsic metric with no loss. Cutting down by an intrinsic ball fixes
the inverse as the horizontal component of the original lift.
-/

@[expose] public section

open Function Set Metric Topology Filter MeasureTheory OneSided.OrbitLeaf unitInterval
open scoped NNReal
namespace OneSided.BlockCharts.StableModel

variable {M E V : Type} [MetricSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {g : M ≃ₜ M} {B : BlockCharts g E V}
  (P : B.StableModel)

def point (x : M) (s : E) := B.φ x (P.graph x s)

@[simp] theorem point_zero (x : M) : P.point x 0 = x := by
  rw [point,P.graph_zero,B.center]

theorem follow_point (x : M) (s : E) (n : ℕ) :
    g^[n] (P.point x s) = B.φ (g^[n] x) (P.traj x s n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',ih,P.follows]

variable [CompactSpace M] {N : ℕ} {A : PathAtlas (power g N)}

theorem graph_core (A : PathAtlas (power g N)) :
    ∃ r > (0 : ℝ), ∀ x s, s ∈ ball 0 r → P.point x s ∈ orbitCore (power g N) A.γ x := by
  obtain ⟨d,hd,h⟩ := uniform_blocks (g := g)
    (P := fun x _ z w => dist (B.φ x z) (B.φ x w) ≤ B.A * dist z w)
    (fun x => (B.germ x).mono fun _ ht => ht.2.2.1)
  refine ⟨min P.R (min d (A.γ/B.A)),lt_min P.pos (lt_min hd (div_pos A.radius_pos B.posA)),
    fun x s hs n => ?_⟩
  rw [mem_ball,dist_zero_right] at hs
  obtain ⟨hs₁,hs'⟩ := lt_min_iff.mp hs
  obtain ⟨hs₂,hs₃⟩ := lt_min_iff.mp hs'
  have ht : dist (P.traj x s (N*n)) 0 ≤ ‖s‖ := by
    have he := P.compare x s 0 hs₁.le (norm_zero.trans_le P.pos.le) (N*n)
    rw [P.center,dist_zero_right s] at he
    exact he.trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ P.nonneg P.lt.le))
  have hh := h (g^[N*n] x) _ ((dist_self _).trans_lt hd) _
    (mem_closedBall.mpr (ht.trans hs₂.le)) _ (mem_closedBall_self hd.le)
  rw [B.center] at hh
  have hu := hh.trans ((mul_le_mul_of_nonneg_left ht B.posA.le).trans
    ((mul_comm _ _).trans_le ((lt_div_iff₀ B.posA).mp hs₃).le))
  rw [← P.follow_point,iterate_mul] at hu
  exact hu

theorem graph_cover (hN : 0 < N) (A : PathAtlas (power g N)) {r : ℝ} (hr : 0 < r) :
    ∃ t > (0 : ℝ), ∀ x (z q : OrbitLeaf A x), q ∈ ball z t →
      (P.coord z.pt q.pt).1 ∈ ball (0 : E) r ∧ P.point z.pt (P.coord z.pt q.pt).1 = q.pt := by
  let block (y : M) (i : Fin N) := g^[i.val] y
  have hc : Continuous block := continuous_pi fun i => g.continuous.iterate i.val
  obtain ⟨δ,hδ,hc'⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hc) P.ρ P.radius
  refine ⟨min δ (r/B.B),lt_min hδ (div_pos hr B.posB),fun x z q hq => ?_⟩
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ((dist_comm _ _).trans_lt (mem_ball.mp hq))
  have he (n : ℕ) : dist (g^[n] z.pt) (g^[n] q.pt) < P.ρ := by
    have hk (k : ℕ) : dist ((power g N)^[k] z.pt) ((power g N)^[k] q.pt) < δ :=
      ((z.reach_dist q).estimate k).trans_lt
        ((mul_le_of_le_one_left dist_nonneg (pow_le_one₀ A.nonneg A.lt.le)).trans_lt h₁)
    have h := (dist_pi_lt_iff P.radius).mp (hc' (hk (n / N)))
      ⟨n % N,Nat.mod_lt n hN⟩
    rw [← Nat.mod_add_div n N,iterate_add_apply,iterate_add_apply,iterate_mul]
    exact h
  obtain ⟨h₃,h₄⟩ := P.lift z.pt q.pt (he 0)
  constructor
  · rw [mem_ball,dist_zero_right]
    exact ((norm_fst_le _).trans h₄).trans_lt
      ((mul_comm _ _).trans_lt ((lt_div_iff₀ B.posB).mp ((z.ambient_le q).trans_lt h₂)))
  · rw [point,graph,P.identify _ _ he 0]
    exact h₃

variable [MeasurableSpace M] [MeasurableSpace E]

/-- The analytic and measurability hypotheses concern the ambient graph
parametrizations. Uniformity is only needed for the metric comparisons. -/
structure FrameData (P : B.StableModel) where
  r : ℝ
  pos : 0 < r
  upper : ∀ x, LipschitzOnWith (33/32) (P.point x) (ball 0 r)
  lower : ∀ x s, s ∈ ball 0 r → ∀ u ∈ ball 0 r,
    dist s u ≤ (33/32 : ℝ) * dist (P.point x s) (P.point x u)
  linear : M → E → E ≃L[ℝ] E
  change : ∀ x s, s ∈ ball 0 r →
    HasStrictFDerivAt (fun u => (P.coord (P.point x s) (P.point x u)).1)
      (linear x s).toContinuousLinearMap s
  measurable : ∃ G : M × E → M, Measurable G ∧ ∀ x s, s ∈ ball 0 r → G (x,s) = P.point x s

variable {P} (F : P.FrameData)

omit [CompactSpace M] in
include F in
theorem FrameData.join {r : ℝ} (hr : r ≤ F.r)
    (hcore : ∀ x s, s ∈ ball 0 r → P.point x s ∈ orbitCore (power g N) A.γ x)
    (x : M) {s u : E} (hs : s ∈ ball 0 r) (hu : u ∈ ball 0 r) :
    Reach (power g N) A.θ ((33/32 : ℝ) * dist s u) (P.point x s) (P.point x u) := by
  let c (t : I) := AffineMap.lineMap s u (t : ℝ)
  have hc (t : I) : c t ∈ ball 0 r := (convex_ball _ _).lineMap_mem hs hu t.property
  refine ⟨fun t => P.point x (c t),by simp [c],by simp [c],fun n a b => ?_⟩
  apply (A.contract x _ _ (hcore _ _ (hc a)) (hcore _ _ (hc b)) n).trans
  have hl := (F.upper x).dist_le_mul _ (ball_subset_ball hr (hc a)) _ (ball_subset_ball hr (hc b))
  unfold c at hl ⊢
  rw [dist_lineMap_lineMap] at hl
  rw [mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg A.nonneg _)
  simpa only [NNReal.coe_div,NNReal.coe_ofNat,Subtype.dist_eq,Real.dist_eq,
    mul_comm (dist s u)] using hl

variable [BorelSpace M] [BorelSpace E]

include F in
/-- Construct actual centered charts in every orbit leaf, at a common
radius. Their inverse germs are the horizontal chart coordinates. -/
theorem FrameData.charts (hN : 0 < N) (A : PathAtlas (power g N)) :
    ∃ ρ > (0 : ℝ), ∀ x, ∃ c : OrbitLeaf A x → OpenPartialHomeomorph E (OrbitLeaf A x),
      Nonempty (FrameGerms c ρ) ∧
      (∀ z s, s ∈ (c z).source → (c z s).pt = P.point z.pt s) ∧
      ∀ z q, q ∈ (c z).target → (c z).symm q = (P.coord z.pt q.pt).1 := by
  classical
  obtain ⟨d,hd,hcore⟩ := P.graph_core A
  let r := min d F.r
  have hr : 0 < r := lt_min hd F.pos
  have hr' : r ≤ F.r := min_le_right _ _
  have hj := F.join (A := A) hr'
    (fun x s hs => hcore x s (ball_subset_ball (min_le_left _ _) hs))
  obtain ⟨t,ht,ht'⟩ := P.graph_cover hN A hr
  let ρ := min r t / 8
  have hp : 0 < ρ := div_pos (lt_min hr ht) (by norm_num)
  have h₁ : 4 * ρ ≤ r := by unfold ρ; linarith [min_le_left r t]
  have h₂ : (33/32 : ℝ) * (4 * ρ) ≤ t := by unfold ρ; linarith [min_le_right r t]
  refine ⟨ρ,hp,fun x => ?_⟩
  have ha (z : OrbitLeaf A x) (s : E) (hs : s ∈ ball 0 r) :
      Asymptotic (power g N) (P.point z.pt s) x := by
    have h := hj z.pt (mem_ball_self hr) hs
    rw [P.point_zero] at h
    exact A.trans z.stable (A.asymptotic h)
  let f (z : OrbitLeaf A x) (s : E) : OrbitLeaf A x :=
    if h : s ∈ ball 0 r then ⟨P.point z.pt s,ha z s h⟩ else z
  let u (z q : OrbitLeaf A x) := (P.coord z.pt q.pt).1
  have he (z) (s : E) (hs : s ∈ ball 0 r) : (f z s).pt = P.point z.pt s := by
    unfold f
    rw [dite_eq_left hs]
  have hf₀ (z) : f z 0 = z := OrbitLeaf.ext ((he z _ (mem_ball_self hr)).trans (P.point_zero _))
  have hl (z) : LipschitzOnWith (33/32) (f z) (ball 0 r) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs v hv
    rw [NNReal.coe_div,NNReal.coe_ofNat,NNReal.coe_ofNat]
    apply OrbitLeaf.dist_le
    rw [he _ _ hs,he _ _ hv]
    exact hj z.pt hs hv
  have hl' (z) (q) (hq : q ∈ ball z t) : u z q ∈ ball 0 r ∧ f z (u z q) = q := by
    obtain ⟨hs,heq⟩ := ht' x z q hq
    exact ⟨hs,OrbitLeaf.ext ((he z _ hs).trans heq)⟩
  have hu (z) : LipschitzOnWith (33/32) (u z) (ball z t) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro p hp q hq
    obtain ⟨hs,hs'⟩ := hl' z p hp
    obtain ⟨hv,hv'⟩ := hl' z q hq
    rw [NNReal.coe_div,NNReal.coe_ofNat,NNReal.coe_ofNat]
    apply (F.lower z.pt _ (ball_subset_ball hr' hs) _ (ball_subset_ball hr' hv)).trans
    rw [← he z _ hs,← he z _ hv,hs',hv']
    exact mul_le_mul_of_nonneg_left (p.ambient_le q) (by norm_num)
  let c (z : OrbitLeaf A x) : OpenPartialHomeomorph E (OrbitLeaf A x) := {
    toFun := f z
    invFun := u z
    source := ball 0 r ∩ f z ⁻¹' ball z t
    target := ball z t
    map_source' := fun _ hs => hs.2
    map_target' := by
      intro q hq
      obtain ⟨hs,hh⟩ := hl' z q hq
      exact ⟨hs,by rwa [mem_preimage,hh]⟩
    left_inv' := by
      intro s hs
      obtain ⟨hv,hv'⟩ := hl' z (f z s) hs.2
      have h := F.lower z.pt _ (ball_subset_ball hr' hv) _ (ball_subset_ball hr' hs.1)
      rw [← he z _ hv,← he z _ hs.1,hv',dist_self,mul_zero] at h
      exact dist_le_zero.mp h
    right_inv' := fun _ hq => (hl' z _ hq).2
    continuousOn_toFun := (hl z).continuousOn.mono inter_subset_left
    continuousOn_invFun := (hu z).continuousOn
    open_source := (hl z).continuousOn.isOpen_inter_preimage isOpen_ball isOpen_ball
    open_target := isOpen_ball }
  have hm : Measurable (fun p : OrbitLeaf A x × E => f p.1 p.2) := by
    apply measurableEmbedding_pt.measurable_comp_iff.mp
    obtain ⟨G,hG,hG'⟩ := F.measurable
    have hme := hG.comp ((continuous_pt.measurable.comp
      (measurable_fst (α := OrbitLeaf A x) (β := E))).prodMk measurable_snd)
    have eq : (pt ∘ (fun p : OrbitLeaf A x × E => f p.1 p.2)) =
        (fun p => if p.2 ∈ ball (0 : E) r then G (p.1.pt,p.2) else p.1.pt) := by
      funext p
      by_cases h : p.2 ∈ ball (0 : E) r
      · rw [ite_eq_left h]
        exact (he _ _ h).trans (hG' _ _ (ball_subset_ball hr' h)).symm
      · simp only [comp_apply,f,dite_eq_right h,ite_eq_right h]
    rw [eq]
    exact Measurable.ite (measurableSet_ball.preimage measurable_snd)
      hme (continuous_pt.measurable.comp measurable_fst)
  refine ⟨c,⟨⟨hp,hf₀,?_,fun _ => ball_subset_ball (by linarith),
    fun z => (hl z).mono inter_subset_left,hu,fun z => F.linear z.pt,?_,?_,
    ⟨_,hm,fun _ _ _ => rfl⟩⟩⟩,fun z s hs => he z s hs.1,fun _ _ _ => rfl⟩
  · intro z s hs
    have hs' := ball_subset_ball h₁ hs
    refine ⟨hs',?_⟩
    have h := (hl z).dist_le_mul _ hs' _ (mem_ball_self hr)
    rw [NNReal.coe_div,NNReal.coe_ofNat,NNReal.coe_ofNat,hf₀] at h
    exact mem_ball.mpr (h.trans_lt ((mul_lt_mul_of_pos_left (mem_ball.mp hs)
      (by norm_num : (0 : ℝ) < 33/32)).trans_le h₂))
  · intro z s hs
    apply (F.change z.pt s (ball_subset_ball hr' hs.1)).congr_of_eventuallyEq
    filter_upwards [isOpen_ball.mem_nhds (show s ∈ ball (0 : E) r from hs.1)] with v hv
    change _ = (P.coord (f z s).pt (f z v).pt).1
    rw [he z s hs.1,he z v hv]
  · exact (measurableSet_ball.preimage measurable_snd).inter
      (measurableSet_lt (hm.dist measurable_fst) measurable_const)


variable [FiniteDimensional ℝ E]

include F in
/-- The Borel versions retain the same coordinate formulas on their
domains. The radius is independent of the leaf. -/
theorem FrameData.frames (hN : 0 < N) (A : PathAtlas (power g N)) :
    ∃ ρ > (0 : ℝ), ∀ x, ∃ c : OrbitLeaf A x → OpenPartialHomeomorph E (OrbitLeaf A x),
      Nonempty (LeafFrames c ρ) ∧
      (∀ z s, s ∈ (c z).source → (c z s).pt = P.point z.pt s) ∧
      ∀ z q, q ∈ (c z).target → (c z).symm q = (P.coord z.pt q.pt).1 := by
  obtain ⟨ρ,hρ,h⟩ := F.charts hN A
  refine ⟨ρ,hρ,fun x => ?_⟩
  obtain ⟨c,⟨H⟩,hs,ht⟩ := h x
  refine ⟨_,⟨H.frames⟩,fun z s hz => ?_,fun z q hq => ?_⟩
  · exact (congrArg pt (FrameGerms.realize_apply c z hz)).trans (hs z s hz)
  · exact (FrameGerms.realize_symm c z hq).trans (ht z q hq)

end OneSided.BlockCharts.StableModel
