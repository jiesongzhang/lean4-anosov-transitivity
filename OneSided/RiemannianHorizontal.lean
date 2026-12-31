module

public import OneSided.MetricSpeed
public import OneSided.BlockDifferential
public import OneSided.ManifoldStable
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Bilinear

/-!
# Horizontal metric comparison from normalization in the tangent space

The distance between two nearby points is asymptotic to the norm of
their difference in tangent coordinates, uniformly in both endpoints.
Strict differentiability then applies to horizontal chords with the
same vertical component, even when both endpoints vary.
-/

@[expose] public section

open Manifold Filter Topology Function Bundle Set
open scoped ContDiff NNReal

namespace OneSided

variable {W H M E V : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] (I : ModelWithCorners ℝ W H)
    [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [IsManifold I 1 M]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : M ≃ₜ M}

namespace MetricSpeed

omit [RiemannianBundle (fun x : M => TangentSpace I x)] in
set_option backward.isDefEq.respectTransparency false in
/-- In tangent coordinates, strict differentiability represents the actual differential. -/
theorem strict_deriv {p : E → M} (hp : ContMDiffAt 𝓘(ℝ,E) I 1 p 0) :
    ∃ T : E →L[ℝ] TangentSpace I (p 0), HasStrictFDerivAt (coord I (p 0) ∘ p) T 0 ∧
      ∀ v : E, T v = mfderiv 𝓘(ℝ,E) I p 0 v := by
  let c := extChartAt I (p 0) ∘ p
  have hx : p 0 ∈ (chartAt H (p 0)).source := by simp
  have hc : ContDiffAt ℝ 1 c 0 :=
    contMDiffAt_iff_contDiffAt.mp (contMDiffAt_extChartAt.comp 0 hp)
  have hd := hc.hasStrictFDerivAt (hc.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  refine ⟨_,(frame I (p 0)).hasStrictFDerivAt.comp 0 hd,fun v => ?_⟩
  have ha : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,W) c 0 =
      mfderiv% (extChartAt I (p 0)) (p 0) ∘L mfderiv 𝓘(ℝ,E) I p 0 :=
    mfderiv_comp 0 (mdifferentiableAt_extChartAt hx) (hp.mdifferentiableAt one_ne_zero)
  have hb : fderiv ℝ c 0 v = mfderiv% (extChartAt I (p 0)) (p 0)
      (mfderiv 𝓘(ℝ,E) I p 0 v) := by
    rw [mfderiv_eq_fderiv] at ha
    exact congr($ha v)
  change frame I (p 0) (fderiv ℝ c 0 v) = _
  rw [hb,← TangentBundle.continuousLinearMapAt_trivializationAt hx]
  exact (trivializationAt W (TangentSpace I) (p 0)).symmL_continuousLinearMapAt
    (FiberBundle.mem_baseSet_trivializationAt' _) _

private theorem metric_estimate {t k ε d b c : ℝ} (hk : 1 < k) (hkt : k < t)
    (hε : 0 < ε) (he : t*ε = t-k) (hb : 0 ≤ b)
    (hl : c ≤ k*d) (hu : d ≤ k*c) (hs : |c-b| ≤ ε*b) :
    d ≤ t*b ∧ b ≤ t*d := by
  have hk' := zero_lt_one.trans hk
  have ht := hk'.trans hkt
  have h₁ := congrArg (fun a => a*b) he
  have h₂ := mul_le_mul_of_nonneg_right hkt.le (mul_nonneg hε.le hb)
  obtain ⟨h₃,h₄⟩ := abs_le.mp hs
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h₄ hk'.le,hu,h₁,h₂]
  · apply le_of_mul_le_mul_left _ hk'
    linarith only [mul_le_mul_of_nonneg_left h₃ ht.le,mul_le_mul_of_nonneg_left hl ht.le,h₁]

variable [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]

/-- Uniform comparison of all chords whose difference vector belongs to
the isometric part of the differential. -/
theorem normalized_secants {p : E → M} (hp : ContMDiffAt 𝓘(ℝ,E) I 1 p 0)
    {t : ℝ} (ht : 1 < t) :
    ∀ᶠ yz : E × E in 𝓝 (0,0),
      ‖mfderiv 𝓘(ℝ,E) I p 0 (yz.1 - yz.2)‖ = ‖yz.1 - yz.2‖ →
      dist (p yz.1) (p yz.2) ≤ t * dist yz.1 yz.2 ∧
      dist yz.1 yz.2 ≤ t * dist (p yz.1) (p yz.2) := by
  obtain ⟨k,hk,hkt⟩ := exists_between ht
  let ε := (t-k) / t
  have ht' := zero_lt_one.trans ht
  have hε : 0 < ε := div_pos (sub_pos.mpr hkt) ht'
  have he : t * ε = t-k := mul_div_cancel₀ _ ht'.ne'
  obtain ⟨T,hT,hd⟩ := strict_deriv I hp
  have hc : Tendsto (fun yz : E × E => (p yz.1,p yz.2)) (𝓝 (0,0)) (𝓝 (p 0,p 0)) :=
    (hp.continuousAt.tendsto.comp (continuous_fst.tendsto _)).prodMk_nhds
      (hp.continuousAt.tendsto.comp (continuous_snd.tendsto _))
  filter_upwards [hT.isLittleO.def hε,hc.eventually (secants I (p 0) hk)] with yz hb hu hm
  apply metric_estimate hk hkt hε he dist_nonneg hu.2 hu.1
  rw [dist_eq_norm,dist_eq_norm]
  have hN : ‖T (yz.1 - yz.2)‖ = ‖yz.1 - yz.2‖ := (congrArg norm (hd _)).trans hm
  exact (show |‖_‖ - ‖yz.1 - yz.2‖| ≤ ε * ‖yz.1 - yz.2‖ from by
    simpa only [hN,Function.comp_apply] using
      (abs_norm_sub_norm_le _ (T (yz.1 - yz.2))).trans hb)

end MetricSpeed

namespace BlockCharts

variable [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] (B : BlockCharts f E V)

/-- Pointwise tangent normalization suffices for the horizontal metric hypothesis. -/
theorem horizontal_of_tangent
    (hc : ∀ x, ContMDiffAt 𝓘(ℝ,E × V) I 1 (B.φ x) 0)
    (hm : B.HorizontalNorm I) : B.HorizontalMetric := by
  intro x t ht
  have hh : Tendsto (fun w : E × E × V => ((w.1,w.2.2),(w.2.1,w.2.2)))
      (𝓝 (0,0,0)) (𝓝 (0,0)) :=
    ((continuous_fst.prodMk continuous_snd.snd).prodMk
      (continuous_snd.fst.prodMk continuous_snd.snd)).tendsto _
  have hn {x y : M} (he : x = y) (v : TangentSpace I x) :
      ‖v‖ = ‖tangentSpaceCast I x y v‖ := by subst y; rfl
  filter_upwards [hh.eventually (MetricSpeed.normalized_secants I (hc x) ht)] with w hw
  have hdist : dist (w.1,w.2.2) (w.2.1,w.2.2) = dist w.1 w.2.1 := by
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
  rw [hdist] at hw
  apply hw
  have hsub : (w.1,w.2.2) - (w.2.1,w.2.2) = (w.1 - w.2.1,0) := by
    ext <;> simp
  rw [hsub,hn (B.center x)]
  exact (hm x _).trans (by simp)

end BlockCharts
end OneSided
