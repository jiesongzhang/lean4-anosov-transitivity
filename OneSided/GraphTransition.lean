module

public import OneSided.UniformGraph
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Differentiable changes of stable graph coordinates

At a point of a stable graph, use a graph centered at its predecessor.
Taking one step gives two horizontal parametrizations of the same
points. The centered derivative is invertible, and the ambient
Lipschitz estimates prevent the other derivative from having a kernel.
The inverse function theorem gives strict differentiability of the
actual change of stable coordinates, including away from the origin.
-/

@[expose] public section
open Set Metric Filter Topology Function
namespace OneSided.BlockCharts

variable {M E V : Type} [MetricSpace M] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] {g : M ≃ₜ M}
  (B : BlockCharts g E V)

/-- For a small jump only the first row of the transition is needed.
The derivative need not be uniform in the two centers. -/
def StrictTransitions : Prop :=
  ∃ r > (0 : ℝ), ∀ a x, dist (g a) x < r →
    ∃ L : E × V →L[ℝ] E, HasStrictFDerivAt (fun z => (B.ψ a x z).1) L 0

variable {B}

private theorem strict_after_precomp [FiniteDimensional ℝ E] {F G : E → E}
    {L : E →L[ℝ] E} {T : E ≃L[ℝ] E} {K : ℝ}
    (hF : HasStrictFDerivAt F L 0)
    (hG : HasStrictFDerivAt (G ∘ F) T.toContinuousLinearMap 0)
    (h : ∀ᶠ w in 𝓝 (0 : E), dist (G (F w)) (G (F 0)) ≤ K * dist (F w) (F 0)) :
    ∃ A : E ≃L[ℝ] E, HasStrictFDerivAt G A.toContinuousLinearMap (F 0) := by
  have bound (v : E) : ‖T v‖ ≤ K * ‖L v‖ := by
    have hu : Tendsto (fun t : ℝ => 0 + t • v) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ => 0 + t • v) := by fun_prop
      simpa using hc.continuousWithinAt (x := 0) (s := {(0 : ℝ)}ᶜ) |>.tendsto
    refine le_of_tendsto_of_tendsto
      (hG.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero.norm
      ((hF.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero.norm.const_mul K) ?_
    filter_upwards [hu.eventually h] with t ht
    rw [norm_smul,norm_smul,mul_left_comm K,← dist_eq_norm,← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left ht (norm_nonneg _)
  have hi : Injective L := by
    intro u v huv
    have he := bound (u-v)
    rw [map_sub L,huv,sub_self,norm_zero,mul_zero] at he
    exact sub_eq_zero.mp (T.injective ((norm_le_zero_iff.mp he).trans (map_zero T).symm))
  let A := (LinearEquiv.ofBijective L.toLinearMap
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
  have hA : HasStrictFDerivAt F A.toContinuousLinearMap 0 := hF
  refine ⟨A.symm.trans T,?_⟩
  have hd := hG
  rw [← hA.localInverse_apply_image] at hd
  refine (hd.comp _ hA.to_localInverse).congr_of_eventuallyEq ?_
  filter_upwards [hA.eventually_right_inverse] with u hu
  simp only [comp_apply,hu]

namespace StableModel

variable [CompactSpace M] (P : B.StableModel)

/-- The orbit of a sufficiently small graph point stays close at all
forward times in the ambient metric. -/
theorem point_stays {d : ℝ} (hd : 0 < d) :
    ∃ r > (0 : ℝ), ∀ x s, s ∈ ball 0 r → ∀ n : ℕ,
      dist (g^[n] x) (g^[n] (P.point x s)) < d := by
  obtain ⟨R,h⟩ := B.transition_bounds zero_lt_one
  refine ⟨min P.R (min R (d/B.A)),lt_min P.pos (lt_min h.pos (div_pos hd B.posA)),
    fun x s hs n => ?_⟩
  rw [mem_ball,dist_zero_right] at hs
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hs
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp h₂
  have ht := P.traj_dist x h₁.le n
  have hh := h.chart (g^[n] x) _ (mem_closedBall.mpr (ht.trans h₃.le)) _
    (mem_closedBall_self h.pos.le)
  rw [B.center] at hh
  rw [dist_comm,P.follow_point]
  exact hh.trans_lt ((mul_le_mul_of_nonneg_left ht B.posA.le).trans_lt
    ((mul_comm _ _).trans_lt ((lt_div_iff₀ B.posA).mp h₄)))

/-- Identification of the coordinates by the preceding transition
from a zero input, simultaneously at all graph centers. -/
theorem point_coord :
    ∃ r > (0 : ℝ), ∀ x s, s ∈ ball 0 r → (P.coord x (P.point x s)).1 = s := by
  obtain ⟨R,h⟩ := B.transition_bounds zero_lt_one
  obtain ⟨d,hd,hc⟩ := P.point_stays (lt_min P.radius (lt_min h.pos (div_pos h.pos B.posB)))
  refine ⟨min d (min P.R R),lt_min hd (lt_min P.pos h.pos),fun x s hs => ?_⟩
  have hx := hc x s (ball_subset_ball (min_le_left _ _) hs) 0
  change dist x (P.point x s) < _ at hx
  obtain ⟨hx₁,hx₂⟩ := lt_min_iff.mp hx
  obtain ⟨hx₃,hx₄⟩ := lt_min_iff.mp hx₂
  obtain ⟨he,hb⟩ := P.lift x _ hx₁
  let y := P.point x s
  have hstep := h.step (g.symm y) x (by rw [g.apply_symm_apply,dist_comm]; exact hx₃)
    0 (mem_closedBall_self h.pos.le)
  have h₁ : P.coord x y ∈ closedBall 0 R := by
    rw [mem_closedBall,dist_zero_right]
    exact hb.trans ((mul_comm _ _).trans_le ((lt_div_iff₀ B.posB).mp hx₄).le)
  rw [mem_ball,dist_zero_right] at hs
  obtain ⟨hs₁,hs₂⟩ := lt_min_iff.mp (lt_min_iff.mp hs).2
  have h₂ : P.graph x s ∈ closedBall 0 R :=
    mem_closedBall.mpr ((P.traj_dist x hs₁.le 0).trans hs₂.le)
  have h₃ := (hstep _ h₁).mp (by rw [B.center,g.apply_symm_apply,he])
  have h₄ := (hstep _ h₂).mp (by rw [B.center,g.apply_symm_apply]; rfl)
  exact (congrArg Prod.fst (h₃.symm.trans h₄)).trans (P.horizontal x s hs₁.le)


omit [CompactSpace M] in
theorem coord_small {R : ℝ} (hR : 0 < R) :
    ∃ d > (0 : ℝ), ∀ x z, dist x z < d →
      B.φ x (P.coord x z) = z ∧ ‖P.coord x z‖ ≤ B.B * dist x z ∧
      P.coord x z ∈ closedBall (0 : E × V) R := by
  refine ⟨min P.ρ (R/B.B),lt_min P.radius (div_pos hR B.posB),fun x z hz => ?_⟩
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hz
  obtain ⟨he,hb⟩ := P.lift _ _ h₁
  refine ⟨he,hb,?_⟩
  rw [mem_closedBall,dist_zero_right]
  exact hb.trans ((mul_comm _ _).trans_le ((lt_div_iff₀ B.posB).mp h₂).le)

private theorem step_coordinates :
    ∃ d > (0 : ℝ), ∀ x a, (∀ n : ℕ, dist (g^[n] x) (g^[n] (g a)) < d) →
      ∀ᶠ w in 𝓝 (0 : E),
        let z := g (P.point a w)
        let u := (B.ψ a x (P.graph a w)).1
        u = (P.coord x z).1 ∧ P.point x u = z ∧
        (B.ψ a (g a) (P.graph a w)).1 = (P.coord (g a) z).1 ∧
        dist (P.coord (g a) z).1 (0 : E) ≤ B.B * B.A * dist u (P.coord x (g a)).1 := by
  obtain ⟨R,h⟩ := B.transition_bounds zero_lt_one
  obtain ⟨δ,hδ,hl⟩ := P.coord_small (lt_min h.pos P.pos)
  let d := min R (min δ P.ρ)/2
  have hd : 0 < d := half_pos (lt_min h.pos (lt_min hδ P.radius))
  have hdR : d < R := (half_lt_self (lt_min h.pos (lt_min hδ P.radius))).trans_le
    (min_le_left _ _)
  have hdδ : d < δ := (half_lt_self (lt_min h.pos (lt_min hδ P.radius))).trans_le
    ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨r,hr,hc⟩ := P.point_stays hd
  refine ⟨d,hd,fun x a ha => ?_⟩
  have hg : Tendsto (P.graph a) (𝓝 0) (𝓝 0) := P.traj_tendsto a 0
  filter_upwards [ball_mem_nhds (0 : E) hr, hg.eventually (closedBall_mem_nhds _ h.pos)]
    with w hw hw'
  let z := g (P.point a w)
  have hz (n : ℕ) : dist (g^[n] (g a)) (g^[n] z) < d := by
    simpa only [iterate_succ_apply,z] using hc a w hw (n+1)
  have hx (n : ℕ) : dist (g^[n] x) (g^[n] z) < min δ P.ρ := by
    have hb := (dist_triangle _ _ _).trans_lt (add_lt_add (ha n) (hz n))
    rw [show d+d = min R (min δ P.ρ) from add_halves _] at hb
    exact hb.trans_le (min_le_right _ _)
  have hx' := fun i => (lt_min_iff.mp (hx i)).2
  have hdρ : d < P.ρ := (half_lt_self (lt_min h.pos (lt_min hδ P.radius))).trans_le
    ((min_le_right _ _).trans (min_le_right _ _))
  have ha' := fun i => (ha i).trans hdρ
  have sub : closedBall (0 : E × V) (min R P.R) ⊆ closedBall 0 R :=
    closedBall_subset_closedBall (min_le_left _ _)
  obtain ⟨he,_,he'⟩ := hl x z (lt_min_iff.mp (hx 0)).1
  obtain ⟨ha₁,_,ha₂⟩ := hl x (g a) ((ha 0).trans hdδ)
  obtain ⟨hz₁,hz₂,hz₃⟩ := hl (g a) z ((hz 0).trans hdδ)
  have h₁ := (h.step a x ((dist_comm _ _).trans_lt ((ha 0).trans hdR))
    _ hw' _ (sub he')).mp (by rw [he]; rfl)
  have h₂ := (h.step a (g a) ((dist_self _).trans_lt h.pos) _ hw' _ (sub hz₃)).mp
    (by rw [hz₁]; rfl)
  dsimp only
  rw [h₁,h₂]
  refine ⟨rfl,?_,rfl,?_⟩
  · rw [point,graph,P.identify _ _ hx']
    exact he
  have hb {v : E × V} (hv : v ∈ closedBall 0 (min R P.R)) : ‖v.1‖ ≤ P.R := by
    rw [mem_closedBall,dist_zero_right] at hv
    exact (norm_fst_le _).trans (hv.trans (min_le_right _ _))
  have hh := P.graph_bound x (hb he') (hb ha₂)
  rw [graph,graph,P.identify _ _ hx',P.identify _ _ ha'] at hh
  have h₃ := h.chart x _ (sub he') _ (sub ha₂)
  rw [he,ha₁,dist_comm] at h₃
  rw [dist_zero_right,mul_assoc]
  exact ((norm_fst_le _).trans hz₂).trans (mul_le_mul_of_nonneg_left
    (h₃.trans (mul_le_mul_of_nonneg_left hh B.posA.le)) B.posB.le)

/-- Strict differentiability with invertible derivative at every point
of a common horizontal parameter ball. -/
theorem graph_transition [FiniteDimensional ℝ E] (h : B.StrictTransitions) :
    ∃ r > (0 : ℝ), ∀ x s, s ∈ ball 0 r → ∃ T : E ≃L[ℝ] E,
      HasStrictFDerivAt (fun u => (P.coord (P.point x s) (P.point x u)).1)
        T.toContinuousLinearMap s := by
  obtain ⟨d,hd,ht⟩ := h
  obtain ⟨e,he,hc⟩ := P.step_coordinates
  obtain ⟨r,hr,hp⟩ := P.point_stays (lt_min hd he)
  obtain ⟨t,ht',htc⟩ := P.point_coord
  refine ⟨min r t,lt_min hr ht',fun x s hs => ?_⟩
  let a := g.symm (P.point x s)
  have ha : g a = P.point x s := g.apply_symm_apply _
  have hnear (i) : dist (g^[i] x) (g^[i] (g a)) < min d e := by
    rw [ha]
    exact hp _ _ (ball_subset_ball (min_le_left _ _) hs) _
  obtain ⟨L,hL⟩ := ht a x ((dist_comm _ _).trans_lt (lt_min_iff.mp (hnear 0)).1)
  have hu := hc x a (fun i => (lt_min_iff.mp (hnear i)).2)
  let F (w) := (B.ψ a x (P.graph a w)).1
  let G (u) := (P.coord (g a) (P.point x u)).1
  have hF : HasStrictFDerivAt F (L.comp (ContinuousLinearMap.inl ℝ E V)) 0 := by
    rw [← P.graph_zero a] at hL
    exact hL.comp _ (P.strict_graph a)
  have hG : HasStrictFDerivAt (G ∘ F) (B.stable a).toContinuousLinearMap 0 := by
    have h₁ := B.strict_at_center a
    rw [← P.graph_zero a] at h₁
    refine ((h₁.comp _ (P.strict_graph a)).fst).congr_of_eventuallyEq ?_
    filter_upwards [hu] with w hw
    change (B.ψ a (g a) (P.graph a w)).1 = (P.coord (g a)
      (P.point x (B.ψ a x (P.graph a w)).1)).1
    rw [hw.2.1,hw.2.2.1]
  have h₀ : F 0 = (P.coord x (g a)).1 := by
    simpa only [point_zero] using hu.self_of_nhds.1
  have h₁ : G (F 0) = 0 := by
    unfold G F
    rw [hu.self_of_nhds.2.1,P.point_zero,P.coord_center]
    rfl
  have h₂ : F 0 = s := by
    rw [h₀,ha,htc _ _ (ball_subset_ball (min_le_right _ _) hs)]
  have hh := strict_after_precomp hF hG (K := B.B * B.A) (by
    filter_upwards [hu] with w hw
    rw [h₁,h₀]
    unfold G F
    rw [hw.2.1]
    exact hw.2.2.2)
  rw [h₂] at hh
  simpa only [G,ha] using hh

end StableModel
end OneSided.BlockCharts
