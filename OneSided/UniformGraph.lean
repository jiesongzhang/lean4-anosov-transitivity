module

public import OneSided.GraphFrames

/-!
# Uniform tangency and metric estimates on stable graphs

The vertical secant expands under the linear part of each transition.
A finite forward excursion controls its initial size by the final
distance and a sum of one-step errors. All radii are uniform in the
choice of graph center. Thus horizontal slice bounds give the same
metric comparison for actual stable parametrizations.
-/

@[expose] public section
open Set Metric Filter Topology Function
open scoped NNReal
namespace OneSided.BlockCharts

variable {M E V : Type} [MetricSpace M] [CompactSpace M] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] {g : M ≃ₜ M}
  (B : BlockCharts g E V)

/-- Coordinate compatibility and a Taylor estimate on one common domain. -/
structure TransitionBounds (R ε : ℝ) : Prop where
  pos : 0 < R
  chart : ∀ x, ∀ z ∈ closedBall (0 : E × V) R, ∀ w ∈ closedBall 0 R,
    dist (B.φ x z) (B.φ x w) ≤ B.A * dist z w
  step : ∀ x y, dist (g x) y < R → ∀ z ∈ closedBall (0 : E × V) R, ∀ w ∈ closedBall 0 R,
    g (B.φ x z) = B.φ y w ↔ B.ψ x y z = w
  error : ∀ x y, dist (g x) y < R → ∀ z ∈ closedBall (0 : E × V) R, ∀ w ∈ closedBall 0 R,
    ‖B.ψ x y z - B.ψ x y w - (B.P x y (z.1-w.1), B.Q x y (z.2-w.2))‖ ≤ ε * dist z w

theorem transition_bounds {ε : ℝ} (hε : 0 < ε) : ∃ R, B.TransitionBounds R ε := by
  let T (x y : M) := (B.P x y).toContinuousLinearMap.prodMap (B.Q x y).toContinuousLinearMap
  let H (x y : M) (z w : E × V) := dist (B.φ x z) (B.φ x w) ≤ B.A * dist z w ∧
    (g (B.φ x z) = B.φ y w ↔ B.ψ x y z = w)
  obtain ⟨R,hR,h⟩ := uniform_derivative_blocks (g := g) (T := T) (P := H)
    (b := ⟨ε,hε.le⟩) (NNReal.coe_pos.mp hε) B.deriv B.error
    (fun x => (B.germ x).mono fun _ ht => ht.2.2)
  refine ⟨R,hR,fun x z hz w hw => ( (h x _ ((dist_self _).trans_lt hR)).2.2 z hz w hw).1,
    fun x y hxy z hz w hw => ((h x y hxy).2.2 z hz w hw).2,fun x y hxy z hz w hw => ?_⟩
  obtain ⟨hd,he,_⟩ := h x y hxy
  rw [dist_eq_norm]
  exact (convex_closedBall _ _).norm_image_sub_le_of_norm_hasFDerivWithin_le' hd he hw hz

variable {B}

omit [CompactSpace M] in
private theorem vertical_bound {R ε : ℝ} (h : B.TransitionBounds R ε) (x : M)
    {z w : E × V} (hz : z ∈ closedBall 0 R) (hw : w ∈ closedBall 0 R) :
    dist z.2 w.2 ≤ dist (B.ψ x (g x) z).2 (B.ψ x (g x) w).2 + ε * dist z w := by
  let T := B.Q x (g x)
  have ht : ‖T.symm.toContinuousLinearMap‖ ≤ B.a := (B.germ x).self_of_nhds.2.1
  have ha : (B.a : ℝ) ≤ 1 :=
    NNReal.coe_le_one.mpr ((le_add_of_nonneg_right B.tolerance.le).trans B.lt.le)
  have hv := T.symm.toContinuousLinearMap.le_opNorm (T (z.2-w.2))
  rw [ContinuousLinearEquiv.coe_coe,T.symm_apply_apply] at hv
  have he := h.error x _ ((dist_self _).trans_lt h.pos) z hz w hw
  rw [dist_eq_norm,dist_eq_norm (B.ψ _ _ _).2]
  exact (hv.trans (mul_le_of_le_one_left (norm_nonneg _) (ht.trans ha))).trans
    ((norm_le_insert _ _).trans (add_le_add le_rfl ((norm_snd_le _).trans he)))

namespace StableModel

variable (P : B.StableModel)

omit [CompactSpace M] in
theorem traj_dist (x : M) {s : E} (hs : ‖s‖ ≤ P.R) (i : ℕ) :
    dist (P.traj x s i) 0 ≤ ‖s‖ := by
  have h := P.compare x s 0 hs (norm_zero.trans_le P.pos.le) i
  rw [P.center,dist_zero_right s] at h
  exact h.trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ P.nonneg P.lt.le))

/-- Uniform small slope of the vertical component. -/
theorem uniform_vertical_small {ε : ℝ} (hε : 0 < ε) :
    ∃ r > (0 : ℝ), ∀ x s, s ∈ ball 0 r → ∀ t ∈ ball 0 r,
      dist (P.graph x s).2 (P.graph x t).2 ≤ ε * dist s t := by
  obtain ⟨n,hn,hn'⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one P.nonneg P.lt).eventually_lt_const
    (half_pos hε)).and (eventually_gt_atTop 0)).exists
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn'
  let b := ε/2 / n
  obtain ⟨R,h⟩ := B.transition_bounds (show 0 < b from div_pos (half_pos hε) hp)
  refine ⟨min P.R R,lt_min P.pos h.pos,fun x s hs t ht => ?_⟩
  have small (u) (hu : u ∈ ball (0 : E) (min P.R R)) :
      ‖u‖ ≤ P.R ∧ ∀ i : ℕ, P.traj x u i ∈ closedBall 0 R := by
    rw [mem_ball,dist_zero_right] at hu
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hu
    exact ⟨h₁.le,fun i => mem_closedBall.mpr ((P.traj_dist x h₁.le i).trans h₂.le)⟩
  have eqn (u) (hu : u ∈ ball (0 : E) (min P.R R)) (i : ℕ) :
      B.ψ (g^[i] x) (g (g^[i] x)) (P.traj x u i) = P.traj x u (i+1) := by
    apply (h.step _ _ ((dist_self _).trans_lt h.pos) _ ((small u hu).2 i) _
      ((small u hu).2 (i+1))).mp
    simpa only [iterate_succ_apply'] using P.follows x u i
  let d (i : ℕ) := dist (P.traj x s i).2 (P.traj x t i).2
  have hd (i : ℕ) : dist (P.traj x s i) (P.traj x t i) ≤ P.q ^ i * dist s t :=
    P.compare x s t (small s hs).1 (small t ht).1 i
  have sum (i : ℕ) : d 0 ≤ d i + i * b * dist s t := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h₁ := vertical_bound h (g^[i] x) ((small s hs).2 i) ((small t ht).2 i)
      rw [eqn s hs,eqn t ht] at h₁
      have h₂ : d i ≤ d (i+1) + b * dist s t :=
        h₁.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
          ((hd i).trans (mul_le_of_le_one_left dist_nonneg (pow_le_one₀ P.nonneg P.lt.le)))
          (div_pos (half_pos hε) hp).le))
      rw [Nat.cast_succ]
      linarith only [ih,h₂]
  have hd' : d n ≤ ε/2 * dist s t :=
    (le_max_right _ _).trans ((hd n).trans (mul_le_mul_of_nonneg_right hn.le dist_nonneg))
  have hf := sum n
  rw [show (n : ℝ) * b = ε/2 from mul_div_cancel₀ _ hp.ne'] at hf
  exact hf.trans ((add_le_add hd' le_rfl).trans_eq (by rw [← add_mul,add_halves]))

end StableModel

/-- Metric comparison only on horizontal slices, uniform in the base point. -/
def UniformHorizontalMetric (B : BlockCharts g E V) : Prop :=
  ∀ t : ℝ, 1 < t → ∃ r > (0 : ℝ), ∀ x : M, ∀ u v : E, ∀ w : V,
    ‖u‖ < r → ‖v‖ < r → ‖w‖ < r →
      dist (B.φ x (u,w)) (B.φ x (v,w)) ≤ t * dist u v ∧
      dist u v ≤ t * dist (B.φ x (u,w)) (B.φ x (v,w))

omit [CompactSpace M] in
theorem UniformHorizontalMetric.horizontal (h : B.UniformHorizontalMetric) :
    B.HorizontalMetric := by
  intro x t ht
  obtain ⟨r,hr,h⟩ := h t ht
  filter_upwards [ball_mem_nhds (0,0,0) hr] with p hp
  rw [mem_ball,Prod.dist_eq,Prod.dist_eq,dist_zero_right,dist_zero_right,dist_zero_right] at hp
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hp
  exact h x _ _ _ h₁ (max_lt_iff.mp h₂).1 (max_lt_iff.mp h₂).2

namespace StableModel

variable (P : B.StableModel)

/-- A common radius gives arbitrary metric precision on actual stable graphs. -/
theorem uniform_graph_metric (h : B.UniformHorizontalMetric) {t : ℝ} (ht : 1 < t) :
    ∃ r > (0 : ℝ), ∀ x s, s ∈ ball 0 r → ∀ u ∈ ball 0 r,
      dist (P.point x s) (P.point x u) ≤ t * dist s u ∧
      dist s u ≤ t * dist (P.point x s) (P.point x u) := by
  obtain ⟨k,hk,hkt⟩ := exists_between ht
  have hk₀ := zero_lt_one.trans hk
  have ht₀ := zero_lt_one.trans ht
  have h₁ : 1 < k * t := hk.trans (lt_mul_of_one_lt_right hk₀ ht)
  have h₂ := zero_lt_one.trans h₁
  let ε := ((t-k)/(k*t))/B.A
  have hε : 0 < ε := div_pos (div_pos (sub_pos.mpr hkt) h₂) B.posA
  have ha : B.A * ε ≤ t-k ∧ k * t * (B.A * ε) ≤ t-k := by
    rw [show B.A * ε = (t-k)/(k*t) from mul_div_cancel₀ _ B.posA.ne',mul_div_cancel₀ _ h₂.ne']
    exact ⟨div_le_self (sub_nonneg.mpr hkt.le) h₁.le,le_rfl⟩
  obtain ⟨d,hd,hh⟩ := h k hk
  obtain ⟨e,he,hv⟩ := P.uniform_vertical_small hε
  obtain ⟨R,hR⟩ := B.transition_bounds hε
  let r := min (min P.R d) (min R e)
  refine ⟨r,lt_min (lt_min P.pos hd) (lt_min hR.pos he),fun x s hs u hu => ?_⟩
  have small (a : E) (ha : a ∈ ball 0 r) :
      ‖a‖ < d ∧ ‖a‖ < R ∧ ‖(P.graph x a).2‖ < d ∧ P.graph x a ∈ closedBall 0 R ∧
      a ∈ ball 0 e ∧ (P.graph x a).1 = a := by
    rw [mem_ball,dist_zero_right] at ha
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ha
    obtain ⟨hp,hd⟩ := lt_min_iff.mp h₁
    obtain ⟨hr,he⟩ := lt_min_iff.mp h₂
    have hg : dist (P.graph x a) 0 ≤ ‖a‖ := P.traj_dist x hp.le 0
    refine ⟨hd,hr,?_,mem_closedBall.mpr (hg.trans hr.le),?_,P.horizontal _ _ hp.le⟩
    · rw [dist_zero_right] at hg
      exact ((norm_snd_le _).trans hg).trans_lt hd
    · rwa [mem_ball,dist_zero_right]
  obtain ⟨h₃,_,h₄,h₅,h₆,h₇⟩ := small s hs
  obtain ⟨h₈,h₉,_,h₁₀,h₁₁,h₁₂⟩ := small u hu
  let v := B.φ x (u,(P.graph x s).2)
  have heq : P.graph x s = (s,(P.graph x s).2) := Prod.ext h₇ rfl
  have hb : dist (P.point x s) v ≤ k * dist s u ∧ dist s u ≤ k * dist (P.point x s) v := by
    rw [point,heq]
    exact hh x _ _ _ h₃ h₈ h₄
  have hc : dist v (P.point x u) ≤ B.A * ε * dist s u := by
    have hm : (u,(P.graph x s).2) ∈ closedBall (0 : E × V) R :=
      mem_closedBall.mpr (max_le ((dist_zero_right _).trans_le h₉.le)
        ((le_max_right _ _).trans (mem_closedBall.mp h₅)))
    rw [mul_assoc]
    refine (hR.chart x _ hm _ h₁₀).trans (mul_le_mul_of_nonneg_left ?_ B.posA.le)
    rw [Prod.dist_eq,h₁₂,dist_self,max_eq_right dist_nonneg]
    exact hv x s h₆ u h₁₁
  constructor
  · linarith only [dist_triangle (P.point x s) v (P.point x u),hb.1,hc,
      mul_le_mul_of_nonneg_right ha.1 (dist_nonneg (x := s) (y := u))]
  · have hi := hb.2.trans (mul_le_mul_of_nonneg_left ((dist_triangle_right _ _ (P.point x u)).trans
      (add_le_add le_rfl hc)) hk₀.le)
    apply le_of_mul_le_mul_left _ hk₀
    linarith only [mul_le_mul_of_nonneg_left hi ht₀.le,
      mul_le_mul_of_nonneg_right ha.2 (dist_nonneg (x := s) (y := u))]

end StableModel
end OneSided.BlockCharts
