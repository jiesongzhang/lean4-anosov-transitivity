module

public import OneSided.RiemannianTransitivity
public import OneSided.TangentOnto
public import OneSided.StableStretch
public import OneSided.LocalMixing
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-!
# Regular ambient parametrizations

The ambient parametrizations need only be continuously differentiable
on a common ball. A uniform lower bound on the original charts prevents
their derivatives from having a kernel, including at noncentral points.
Strict differentiability of short jumps follows by cancelling the outer
parametrization in the equation defining the transition. No local
inverse or smooth dependence on the center is assumed.
-/

@[expose] public section

open Manifold Filter Topology Function Bundle Set Metric
open scoped ContDiff NNReal

namespace OneSided

namespace MetricSpeed

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem embedding {q : X → Y} {w : X} {T : X →L[ℝ] Y} {L : ℝ}
    (hL : 0 ≤ L) (hq : HasFDerivAt q T w)
    (h : ∀ᶠ z in 𝓝 w, dist z w ≤ L * dist (q z) (q w)) :
    IsEmbedding T := by
  have hb (v : X) : ‖v‖ ≤ L * ‖T v‖ := by
    have ht : Tendsto (fun t : ℝ => w + t • v) (𝓝[≠] 0) (𝓝 w) := by
      have hc : Continuous (fun t : ℝ => w + t • v) := by fun_prop
      simpa using hc.continuousWithinAt (x := 0) (s := {(0 : ℝ)}ᶜ) |>.tendsto
    apply ge_of_tendsto ((hq.hasLineDerivAt v).tendsto_slope_zero.norm.const_mul L)
    filter_upwards [ht.eventually h,self_mem_nhdsWithin] with t hh ht₀
    have hp : t ≠ 0 := ht₀
    rw [norm_smul,← dist_eq_norm,mul_left_comm L]
    apply le_trans _ (mul_le_mul_of_nonneg_left hh (norm_nonneg _))
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,norm_inv,
      ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp),one_mul]
  have ha : AntilipschitzWith ⟨L,hL⟩ T := AntilipschitzWith.of_le_mul_dist fun x y => by
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact hb _
  exact ha.isEmbedding T.continuous

private theorem strict_of_comp {q : X → Y} {p : X → X} {a : X} {D : X →L[ℝ] X}
    {L : ℝ} (hL : 0 ≤ L) (hp : HasFDerivAt p D a)
    (hq : ContDiffAt ℝ 1 q (p a)) (hc : ContDiffAt ℝ 1 (q ∘ p) a)
    (h : ∀ᶠ z in 𝓝 (p a), dist z (p a) ≤ L * dist (q z) (q (p a))) :
    HasStrictFDerivAt p D a := by
  have hd := (hq.differentiableAt one_ne_zero).hasFDerivAt
  exact HasStrictFDerivAt.of_comp_of_isEmbedding hp.continuousAt
    (hq.hasStrictFDerivAt hd one_ne_zero) (embedding hL hd h)
    (hc.hasStrictFDerivAt (hd.comp a hp) one_ne_zero) EventuallyEq.rfl

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [IsManifold I 1 M]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]

omit [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
private theorem regular_coord {a : X} {p : X → M} {x : M}
    (hp : ContMDiffAt 𝓘(ℝ,X) I 1 p a) (hx : p a = x) :
    ContDiffAt ℝ 1 (coord I x ∘ p) a := by
  subst x
  have hc := contMDiffAt_iff_contDiffAt.mp (contMDiffAt_extChartAt.comp a hp)
  exact (frame I (p a)).contDiff.contDiffAt.comp a hc

/-- Strict differentiability after cancelling a regular parametrization
that bounds distances from below. -/
theorem cancel_param {q : X → M} {p : X → X} {a : X} {D : X →L[ℝ] X}
    {L : ℝ} (hL : 0 ≤ L) (hp : HasFDerivAt p D a)
    (hq : ContMDiffAt 𝓘(ℝ,X) I 1 q (p a)) (hc : ContMDiffAt 𝓘(ℝ,X) I 1 (q ∘ p) a)
    (h : ∀ᶠ z in 𝓝 (p a), dist z (p a) ≤ L * dist (q z) (q (p a))) :
    HasStrictFDerivAt p D a := by
  let x := q (p a)
  have ht : Tendsto (fun z => (q z,x)) (𝓝 (p a)) (𝓝 (x,x)) :=
    hq.continuousAt.tendsto.prodMk_nhds tendsto_const_nhds
  apply strict_of_comp (show 0 ≤ L*2 by positivity) hp (regular_coord hq rfl)
    (regular_coord hc rfl)
  filter_upwards [h,ht.eventually (secants I x (show (1:ℝ)<2 by norm_num))] with z hz hs
  rw [mul_assoc]
  exact hz.trans (mul_le_mul_of_nonneg_left hs.1 hL)

end MetricSpeed

namespace BlockCharts

variable {W H M E V : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : M ≃ₜ M} {B : BlockCharts f E V}

/-- Pointwise continuous differentiability on a common ball, with no
hypothesis on the existence or regularity of inverse parametrizations. -/
def RegularCharts (B : BlockCharts f E V) (I : ModelWithCorners ℝ W H) : Prop :=
  ∃ d > (0 : ℝ), ∀ x z, ‖z‖ < d → ContMDiffAt 𝓘(ℝ,E × V) I 1 (B.φ x) z

theorem RegularCharts.center (hc : B.RegularCharts I) (x : M) :
    ContMDiffAt 𝓘(ℝ,E × V) I 1 (B.φ x) 0 := by
  obtain ⟨d,hd,h⟩ := hc
  exact h x 0 (norm_zero.trans_lt hd)

variable [CompactSpace M]

omit [ChartedSpace H M] in
private theorem jump_deriv (B : BlockCharts f E V) :
    ∃ r > (0 : ℝ), ∀ a x, dist (f a) x < r →
      HasFDerivAt (B.ψ a x) (B.D a x 0) 0 := by
  obtain ⟨r,hr,h⟩ := uniform_blocks (g := f)
    (P := fun a x z (_ : E × V) => HasFDerivAt (B.ψ a x) (B.D a x z) z)
    (fun a => (show Tendsto (fun t : M × M × (E × V) × (E × V) => (t.1,t.2.1,t.2.2.1))
      (𝓝 (a,f a,0,0)) (𝓝 (a,f a,0)) from
      (continuous_fst.prodMk (continuous_snd.fst.prodMk continuous_snd.snd.fst)).continuousAt
      ).eventually (B.deriv a))
  exact ⟨r,hr,fun a x hax => h a x hax 0 (mem_closedBall_self hr.le)
    0 (mem_closedBall_self hr.le)⟩

variable [RiemannianBundle (fun x : M => TangentSpace I x)] [IsManifold I 1 M]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]

/-- The actual transition is strictly differentiable at zero for
every sufficiently short jump, including jumps off the exact orbit. -/
theorem RegularCharts.strict (hc : B.RegularCharts I) (hf : ContMDiff I I 1 f)
    (m : B.UniformHorizontalMetric) : B.StrictTransitions := by
  obtain ⟨R,h⟩ := B.transition_bounds zero_lt_one
  obtain ⟨s,hs,L,hL,hl⟩ := m.chart_lower
  obtain ⟨r,hr,hd⟩ := B.jump_deriv
  obtain ⟨d,hd',hφ⟩ := hc
  have hu := lt_min h.pos (lt_min hs hd')
  obtain ⟨δ,hδ,hlift⟩ := B.small_lifts (half_pos hu)
  refine ⟨min r (min R δ),lt_min hr (lt_min h.pos hδ),fun a x hax => ?_⟩
  obtain ⟨ha,ha'⟩ := lt_min_iff.mp hax
  obtain ⟨ha₁,ha₂⟩ := lt_min_iff.mp ha'
  obtain ⟨v,hv,_,hv'⟩ := hlift x (f a) ((dist_comm _ _).trans_lt ha₂)
  have hv₀ := lt_min_iff.mp (hv'.trans_lt (half_lt_self hu))
  have hw : B.ψ a x 0 = v :=
    (h.step a x ha₁ 0 (mem_closedBall_self h.pos.le) v
      (mem_closedBall_zero_iff.mpr hv₀.1.le)).mp (by rw [hv,B.center])
  have hR : B.ψ a x 0 ∈ ball 0 R := by rw [hw,mem_ball,dist_zero_right]; exact hv₀.1
  have hw' : B.ψ a x 0 ∈ ball 0 s := by
    rw [hw,mem_ball,dist_zero_right]
    exact (lt_min_iff.mp hv₀.2).1
  have hp := hd a x ha
  have hq : ContMDiffAt 𝓘(ℝ,E × V) I 1 (B.φ x) (B.ψ a x 0) := by
    rw [hw]
    exact hφ x _ (lt_min_iff.mp hv₀.2).2
  have hcomp : ContMDiffAt 𝓘(ℝ,E × V) I 1 (B.φ x ∘ B.ψ a x) 0 := by
    apply ((hf _).comp 0 (hφ a _ (norm_zero.trans_lt hd'))).congr_of_eventuallyEq
    filter_upwards [closedBall_mem_nhds (0 : E × V) h.pos,
      hp.continuousAt.eventually (isOpen_ball.mem_nhds hR)] with z hz hψ
    exact ((h.step a x ha₁ z hz (B.ψ a x z) (ball_subset_closedBall hψ)).mpr rfl).symm
  have hstrict := MetricSpeed.cancel_param hL.le hp hq hcomp
    (eventually_of_mem (isOpen_ball.mem_nhds hw') fun z hz =>
      hl x z (B.ψ a x 0) (mem_closedBall_zero_iff.mp (ball_subset_closedBall hz))
        (mem_closedBall_zero_iff.mp (ball_subset_closedBall hw')))
  exact ⟨_,(ContinuousLinearMap.fst ℝ E V).hasStrictFDerivAt.comp 0 hstrict⟩

variable [ConnectedSpace M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    {J : M → M → E ≃ₗᵢ[ℝ] E}

/-- The dimension of the model follows automatically from the chart data. -/
theorem RegularCharts.dimension (hc : B.RegularCharts I) (G : B.HolderChords J)
    (hm : B.HorizontalNorm I) :
    Module.finrank ℝ E + Module.finrank ℝ V = Module.finrank ℝ W := by
  have m := B.horizontal_of_tangent I hc.center hm
  exact B.dimension (fun x => (hc.center x).mdifferentiableAt one_ne_zero)
    ((G.settings m).uniform_horizontal G)

/-- The Riemannian comparison needs only regularity of the parametrizations.
Their dimension and the inverse bounds are derived from the lifting property. -/
theorem RegularCharts.transitive_of_stretch (hc : B.RegularCharts I) (G : B.HolderChords J)
    (hm : B.HorizontalNorm I) (hf : ContMDiff I I 1 f) (h : StableRate I f) : Transitive f := by
  have m := B.horizontal_of_tangent I hc.center hm
  have ht := hc.strict hf ((G.settings m).uniform_horizontal G)
  rcases subsingleton_or_nontrivial M with hM | hM
  · apply transitive_iff.mpr
    rintro U V _ ⟨x,hx⟩ _ ⟨y,hy⟩
    exact ⟨0,x,hx,by rwa [Subsingleton.elim (f^[0] x) y]⟩
  let := B.nontrivial_horizontal G m
  exact B.transitive_of_local_charts G m ht
    (G.zeroRate_of_stable m (hf.mdifferentiable one_ne_zero)
      (fun x => (hc.center x).mdifferentiableAt one_ne_zero) hm h)

/-- Equation (1.1) on the stable tangent spaces of the original map implies
transitivity, with the regular chart family allowed on any positive iterate. -/
theorem RegularCharts.power_transitive {N : ℕ} (hN : 0 < N)
    {C : BlockCharts (power f N) E V} (hc : C.RegularCharts I) (G : C.HolderChords J)
    (hm : C.HorizontalNorm I) (hf : ContMDiff I I 1 f) (hi : ContMDiff I I 1 f.symm)
    (h : stableSpace.Equation11 (hf.mdifferentiable one_ne_zero) (hi.mdifferentiable one_ne_zero)) :
    Transitive (power f N) :=
  hc.transitive_of_stretch G hm (hf.iterate N)
    (((stableSpace.equation11_iff_stretch hf hi).mp h).power hf hN)

theorem RegularCharts.transitive (hc : B.RegularCharts I) (G : B.HolderChords J)
    (hm : B.HorizontalNorm I) (hf : ContMDiff I I 1 f) (hi : ContMDiff I I 1 f.symm)
    (h : stableSpace.Equation11 (hf.mdifferentiable one_ne_zero) (hi.mdifferentiable one_ne_zero)) :
    Transitive f :=
  hc.transitive_of_stretch G hm hf ((stableSpace.equation11_iff_stretch hf hi).mp h)

/-- A regular chart family on one positive iterate suffices for the
open-set hitting property of the original map. -/
theorem RegularCharts.transitive_of_power {N : ℕ} (hN : 0 < N)
    {C : BlockCharts (power f N) E V} (hc : C.RegularCharts I) (G : C.HolderChords J)
    (hm : C.HorizontalNorm I) (hf : ContMDiff I I 1 f) (hi : ContMDiff I I 1 f.symm)
    (h : stableSpace.Equation11 (hf.mdifferentiable one_ne_zero) (hi.mdifferentiable one_ne_zero)) :
    Transitive f :=
  of_iterate (N := N) (hc.power_transitive hN G hm hf hi h)

/-- Mixing on the original time scale, with no distortion input on the
complementary bundle. -/
theorem RegularCharts.mixing_of_power {N : ℕ} (hN : 0 < N)
    {C : BlockCharts (power f N) E V} (hc : C.RegularCharts I) (G : C.HolderChords J)
    (hm : C.HorizontalNorm I) (hf : ContMDiff I I 1 f) (hi : ContMDiff I I 1 f.symm)
    (h : stableSpace.Equation11 (hf.mdifferentiable one_ne_zero) (hi.mdifferentiable one_ne_zero)) :
    Mixing f :=
  mixing_of_iterate hN (C.mixing_of_transitive (hc.power_transitive hN G hm hf hi h))

end BlockCharts
end OneSided
