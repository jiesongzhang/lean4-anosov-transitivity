module

public import OneSided.AmbientLipschitz
public import OneSided.UniformGraph

/-!
# A uniform lower bound for the whole ambient chart

Given two chart coordinates, recenter at the first image and lift the
second image in that chart. Compare the two transitions into one common
target chart. The vertical expansion bounds the vertical difference,
and the near-isometry on horizontal slices bounds the other component.
The chart need not be assumed injective.
-/

@[expose] public section

open Metric Set Topology Function Filter
open scoped NNReal

namespace OneSided.BlockCharts

variable {M E V : Type} [MetricSpace M] [CompactSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : M ≃ₜ M} {B : BlockCharts f E V} {R ε : ℝ}

namespace TransitionBounds

variable (h : B.TransitionBounds R ε)
include h

omit [CompactSpace M] in
private theorem center_dist (x : M) {z : E × V} (hz : ‖z‖ ≤ R) :
    dist (B.φ x z) x ≤ B.A * ‖z‖ := by
  have hh := h.chart x z (mem_closedBall.mpr ((dist_zero_right z).trans_le hz)) 0
    (mem_closedBall_self h.pos.le)
  rwa [B.center,dist_zero_right] at hh

/-- On a small ball, all short jumps have bounded output, including
jumps whose second center differs from the exact image. -/
private theorem jump_bound :
    ∃ r > (0 : ℝ), r ≤ R ∧ ∀ x y, dist (f x) y < r → ∀ z,
      ‖z‖ ≤ r → ‖B.ψ x y z‖ ≤ R := by
  obtain ⟨δ,hδ,hl⟩ := B.small_lifts h.pos
  obtain ⟨d,hd,hf⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) (δ/2) (half_pos hδ)
  let r := min R (min (δ/2) (d/B.A/2))
  have hr := lt_min h.pos (lt_min (half_pos hδ) (half_pos (div_pos hd B.posA)))
  have hr' : r ≤ R := min_le_left _ _
  refine ⟨r,hr,hr',?_⟩
  intro x y hxy z hz
  have h₁ : dist (B.φ x z) x < d := by
    refine (h.center_dist x (hz.trans hr')).trans_lt ?_
    rw [mul_comm]
    exact (lt_div_iff₀ B.posA).mp ((hz.trans
      ((min_le_right _ _).trans (min_le_right _ _))).trans_lt (half_lt_self (div_pos hd B.posA)))
  have h₂ : dist y (f (B.φ x z)) < δ := by
    rw [dist_comm]
    have ht := (lt_min_iff.mp (lt_min_iff.mp hxy).2).1
    linarith [dist_triangle (f (B.φ x z)) (f x) y,hf h₁]
  obtain ⟨w,hw,_,hw'⟩ := hl _ _ h₂
  have he := (h.step x y (hxy.trans_le hr') z
    (mem_closedBall.mpr ((dist_zero_right z).trans_le (hz.trans hr'))) w
    (mem_closedBall.mpr ((dist_zero_right w).trans_le hw'))).mp hw.symm
  exact (congrArg norm he).trans_le hw'

/-- A common upper bound for the change in the output as the input
moves away from zero in a short jump. -/
private theorem jump_slope (he : 0 < ε) :
    ∃ r > (0 : ℝ), r ≤ R ∧ ∃ L > (0 : ℝ), ∀ x y, dist (f x) y < r → ∀ z, ‖z‖ ≤ r →
      ‖B.ψ x y z‖ ≤ R ∧ ‖B.ψ x y z - B.ψ x y 0‖ ≤ L * ‖z‖ := by
  obtain ⟨r,hr,hr',hb⟩ := h.jump_bound
  have hR := h.pos
  refine ⟨r,hr,hr',(R + R + ε*r) / r + ε, by positivity,?_⟩
  intro x y hxy z hz
  let T := (B.P x y).toContinuousLinearMap.prodMap (B.Q x y).toContinuousLinearMap
  have herr (u : E × V) (hu : ‖u‖ ≤ r) :
      ‖B.ψ x y u - B.ψ x y 0 - T u‖ ≤ ε * ‖u‖ := by
    have H := h.error x y (hxy.trans_le hr') u
      (mem_closedBall.mpr ((dist_zero_right _).trans_le (hu.trans hr'))) 0
      (mem_closedBall_self hR.le)
    simp only [dist_zero_right, Prod.fst_zero, Prod.snd_zero, sub_zero] at H
    exact H
  have hb' (u : E × V) (hu : ‖u‖ ≤ r) : ‖T u‖ ≤ R + R + ε*r :=
    (norm_le_insert _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add (hb _ _ hxy u hu)
        (hb _ _ hxy 0 (norm_zero.trans_le hr.le))))
      ((herr u hu).trans (mul_le_mul_of_nonneg_left hu he.le)))
  refine ⟨hb x y hxy z hz,?_⟩
  rw [add_mul]
  exact (norm_le_norm_add_norm_sub' _ _).trans
    (add_le_add (linear_bound_on_ball hr T hb' z) (herr z hz))

/-- Recenter at the chart image of w, then compare transitions to the
chart at the exact image of the original center. -/
theorem common_target (he : 0 < ε) :
    ∃ d > (0 : ℝ), d ≤ R ∧ ∃ K > (0 : ℝ), ∀ x z w, ‖z‖ ≤ d → ‖w‖ ≤ d →
      dist (B.ψ x (f x) z) (B.ψ x (f x) w) ≤ K * dist (B.φ x z) (B.φ x w) := by
  obtain ⟨r,hr,hr',L,hL,hj⟩ := h.jump_slope he
  obtain ⟨δ,hδ,hl⟩ := B.small_lifts hr
  obtain ⟨u,hu,hf⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) r hr
  let d := min r (min (u / 2) (δ / 4) / B.A)
  have hd : 0 < d := lt_min hr (div_pos (lt_min (by positivity) (by positivity)) B.posA)
  have hd' : d ≤ R := (min_le_left _ _).trans hr'
  have hsmall (x : M) (z : E × V) (hz : ‖z‖ ≤ d) :
      dist (B.φ x z) x ≤ min (u / 2) (δ / 4) := by
    apply (h.center_dist x (hz.trans hd')).trans
    rw [mul_comm]
    exact (le_div_iff₀ B.posA).mp (hz.trans (min_le_right _ _))
  refine ⟨d,hd,hd',L*B.B,mul_pos hL B.posB,?_⟩
  intro x z w hz hw
  let y := B.φ x w
  have hd₁ := hsmall x z hz
  have hd₂ := hsmall x w hw
  have hxy : dist (f y) (f x) < r :=
    hf ((hd₂.trans (min_le_left _ _)).trans_lt (half_lt_self hu))
  have hnear : dist y (B.φ x z) < δ := by
    unfold y
    linarith [dist_triangle_right (B.φ x w) (B.φ x z) x,
      hd₁.trans (min_le_right _ _),hd₂.trans (min_le_right _ _)]
  obtain ⟨v,hv,hv',hv''⟩ := hl _ _ hnear
  have eqn (s t : E × V) (hs : ‖s‖ ≤ r) (ht : ‖t‖ ≤ r) (heq : B.φ y t = B.φ x s) :
      B.ψ x (f x) s = B.ψ y (f x) t := by
    have h₀ := (dist_self (f x)).trans_lt hr
    have ho : B.ψ x (f x) s ∈ closedBall 0 R := mem_closedBall.mpr
      ((dist_zero_right _).trans_le (hj _ _ h₀ s hs).1)
    have h₁ := (h.step _ _ (h₀.trans_le hr') s
      (mem_closedBall.mpr ((dist_zero_right _).trans_le (hs.trans hr'))) _ ho).mpr rfl
    symm
    apply (h.step _ _ (hxy.trans_le hr') t
      (mem_closedBall.mpr ((dist_zero_right _).trans_le (ht.trans hr'))) _ ho).mp
    rw [heq]
    exact h₁
  have hz' := eqn z v (hz.trans (min_le_left _ _)) hv'' hv
  have hw' := eqn w 0 (hw.trans (min_le_left _ _)) (norm_zero.trans_le hr.le) (B.center y)
  rw [hz',hw',dist_eq_norm (B.ψ _ _ _),mul_assoc,dist_comm (B.φ x z)]
  exact (hj _ _ hxy _ hv'').2.trans (mul_le_mul_of_nonneg_left hv' hL.le)

omit [CompactSpace M] in
private theorem vertical (x : M) {z w : E × V}
    (hz : z ∈ closedBall 0 R) (hw : w ∈ closedBall 0 R) :
    dist z.2 w.2 ≤ dist (B.ψ x (f x) z) (B.ψ x (f x) w) + ε * dist z w := by
  let Q := B.Q x (f x)
  have ht : ‖Q.symm.toContinuousLinearMap‖ ≤ B.a := (B.germ x).self_of_nhds.2.1
  have hq : (B.a : ℝ) ≤ 1 :=
    NNReal.coe_le_one.mpr ((le_add_of_nonneg_right B.tolerance.le).trans B.lt.le)
  have h₁ := Q.symm.toContinuousLinearMap.le_opNorm (Q (z.2 - w.2))
  rw [ContinuousLinearEquiv.coe_coe,Q.symm_apply_apply] at h₁
  have h₂ := h.error x _ ((dist_self _).trans_lt h.pos) z hz w hw
  rw [dist_eq_norm,dist_eq_norm (B.ψ _ _ _)]
  let d := B.ψ x (f x) z - B.ψ x (f x) w
  exact (h₁.trans (mul_le_of_le_one_left (norm_nonneg _) (ht.trans hq))).trans
    ((norm_le_insert d.2 (Q (z.2 - w.2))).trans (add_le_add (norm_snd_le d) ((norm_snd_le _).trans h₂)))

end TransitionBounds

/-- The inverse chart is uniformly Lipschitz, even on chords that are
not contained in any horizontal slice. -/
theorem UniformHorizontalMetric.chart_lower (m : B.UniformHorizontalMetric) :
    ∃ r > (0 : ℝ), ∃ L > (0 : ℝ), ∀ x z w, ‖z‖ ≤ r → ‖w‖ ≤ r →
      dist z w ≤ L * dist (B.φ x z) (B.φ x w) := by
  let H := 1 + 2 * B.A
  let ε := 1 / (2*H)
  have hA := B.posA
  have hH : 0 < H := by unfold H; positivity
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨R,h⟩ := B.transition_bounds he
  obtain ⟨d,hd,hdR,K,hK,hg⟩ := h.common_target he
  obtain ⟨s,hs,hhor⟩ := m 2 (by norm_num)
  let r := min d (s/2)
  have hr : r ≤ R := (min_le_left _ _).trans hdR
  have hr' : r < s := (min_le_right _ _).trans_lt (half_lt_self hs)
  refine ⟨r,lt_min hd (half_pos hs),2*(2+H*K),by positivity,?_⟩
  intro x z w hz hw
  have hz' : z ∈ closedBall 0 R := mem_closedBall.mpr ((dist_zero_right _).trans_le (hz.trans hr))
  have hw' : w ∈ closedBall 0 R := mem_closedBall.mpr ((dist_zero_right _).trans_le (hw.trans hr))
  have hz₂ := (norm_snd_le z).trans hz
  have hw₁ := (norm_fst_le w).trans hw
  have hm : (w.1,z.2) ∈ closedBall (0 : E × V) R := mem_closedBall.mpr
    ((dist_zero_right _).trans_le ((max_le hw₁ hz₂).trans hr))
  let W := dist z.2 w.2
  let D := dist (B.φ x z) (B.φ x w)
  have hv : W ≤ K*D + ε * dist z w := (h.vertical x hz' hw').trans
    (add_le_add_left (hg x z w (hz.trans (min_le_left _ _)) (hw.trans (min_le_left _ _))) _)
  have ha := (hhor x z.1 w.1 z.2 (((norm_fst_le z).trans hz).trans_lt hr')
    (hw₁.trans_lt hr') (hz₂.trans_lt hr')).2
  have hb := h.chart x w hw' _ hm
  have hwz : dist w (w.1,z.2) = W := by
    rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,dist_comm]
  rw [hwz] at hb
  have h₁ : dist z.1 w.1 ≤ 2 * (D + B.A * W) :=
    ha.trans (mul_le_mul_of_nonneg_left
      ((dist_triangle _ (B.φ x w) _).trans (add_le_add_right hb _)) (by norm_num))
  have ht : dist z w ≤ 2*D + H*W := by
    rw [Prod.dist_eq]
    have hn : 0 ≤ W := dist_nonneg
    have hp : 0 ≤ D := dist_nonneg
    unfold H
    exact max_le (by linarith only [h₁,hn]) (by linarith only [mul_nonneg hA.le hn,hp])
  have hg' := mul_le_mul_of_nonneg_left hv hH.le
  rw [mul_add, ← mul_assoc H ε, show H * ε = (1 : ℝ)/2 from by unfold ε; field_simp] at hg'
  change dist z w ≤ 2*(2+H*K)*D
  linarith only [ht,hg']

/-- Injectivity on a common ball follows from the horizontal comparison. -/
theorem UniformHorizontalMetric.injOn (m : B.UniformHorizontalMetric) :
    ∃ r > (0 : ℝ), ∀ x, InjOn (B.φ x) (closedBall 0 r) := by
  obtain ⟨r,hr,L,_,h⟩ := m.chart_lower
  refine ⟨r,hr,fun x z hz w hw he => ?_⟩
  have hh := h x z w (mem_closedBall_zero_iff.mp hz) (mem_closedBall_zero_iff.mp hw)
  rw [he,dist_self,mul_zero] at hh
  exact dist_eq_zero.mp (le_antisymm hh dist_nonneg)

end OneSided.BlockCharts
