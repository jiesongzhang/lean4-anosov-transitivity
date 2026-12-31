module

public import OneSided.ProjectedLog
public import OneSided.MetricSpeed
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Projected logarithm estimates in fixed tangent coordinates

It suffices to give Hölder matrices for the stable projection locally
and a continuously differentiable expression for the logarithm in a
fixed chart. This separates the regularity of the invariant splitting
from the regularity of the ambient local addition.
-/

@[expose] public section
open Manifold Function Filter Bundle Topology Metric Set
open scoped NNReal

namespace OneSided

private theorem evaluate_holder {M X W E : Type} [MetricSpace M]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : M} {c : M → X} (hc : ContinuousAt c x)
    (hs : ∀ᶠ t : M × M in 𝓝 (x,x), dist (c t.1) (c t.2) ≤ 2 * dist t.1 t.2)
    {P : M → W →L[ℝ] E} {g : X × X → W} (hg : ContDiffAt ℝ 1 g (c x,c x))
    {K α : ℝ} (hk : 0 ≤ K) (ha : 0 < α) (ha' : α ≤ 1)
    (hp : ∀ᶠ t : M × M in 𝓝 (x,x), ‖P t.2 - P t.1‖ ≤ K * dist t.1 t.2 ^ α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : M × M × M in 𝓝 (x,x,x),
      dist (P t.2.1 (g (c t.2.1,c t.2.2))) (P t.1 (g (c t.1,c t.2.2))) ≤
        C * dist t.1 t.2.1 ^ α := by
  obtain ⟨L,s,hs₀,hl⟩ := hg.exists_lipschitzOnWith
  let B := ‖g (c x,c x)‖ + 1
  let R := ‖P x‖ + K
  have hR : 0 ≤ R := add_nonneg (norm_nonneg _) hk
  have hB : 0 ≤ B := by unfold B; positivity
  have hsmall : ∀ᶠ t : M × M in 𝓝 (x,x), dist t.1 t.2 ≤ 1 :=
    ((continuous_fst.dist continuous_snd).tendsto (x,x)).eventually
      (ge_mem_nhds ((dist_self x).trans_lt zero_lt_one))
  have hP : ∀ᶠ y in 𝓝 x, ‖P y‖ ≤ R := by
    have ht : Tendsto (fun y => (x,y)) (𝓝 x) (𝓝 (x,x)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [ht.eventually hp,ht.eventually hsmall] with y hy hy'
    have he : dist x y ^ α ≤ 1 := Real.rpow_le_one dist_nonneg hy' ha.le
    have hu := norm_le_norm_add_norm_sub (P x) (P y)
    rw [norm_sub_rev] at hu
    exact hu.trans (add_le_add (le_refl _) (hy.trans (mul_le_of_le_one_right hk he)))
  have hbound : ∀ᶠ z in 𝓝 (c x,c x), z ∈ s ∧ ‖g z‖ ≤ B :=
    (eventually_mem_set.mpr hs₀).and
      (hg.continuousAt.norm.eventually (ge_mem_nhds (lt_add_one _)))
  have hxy : Tendsto (fun t : M × M × M => (t.1,t.2.1))
      (𝓝 (x,x,x)) (𝓝 (x,x)) := (continuous_fst.prodMk continuous_snd.fst).tendsto _
  have hy : Tendsto (fun t : M × M × M => t.2.1) (𝓝 (x,x,x)) (𝓝 x) :=
    continuous_snd.fst.tendsto _
  have hxz : Tendsto (fun t : M × M × M => (t.1,t.2.2))
      (𝓝 (x,x,x)) (𝓝 (x,x)) := (continuous_fst.prodMk continuous_snd.snd).tendsto _
  have hyz : Tendsto (fun t : M × M × M => t.2) (𝓝 (x,x,x)) (𝓝 (x,x)) :=
    continuous_snd.tendsto _
  have ht : Tendsto (fun z : M × M => (c z.1,c z.2)) (𝓝 (x,x)) (𝓝 (c x,c x)) :=
    hc.tendsto.prodMap_nhds hc.tendsto
  refine ⟨R * (L * 2) + K * B,by positivity,?_⟩
  filter_upwards [hy.eventually hP,hxy.eventually hp,hxy.eventually hs,hxy.eventually hsmall,
    hxz.eventually (ht.eventually hbound),hyz.eventually (ht.eventually hbound)]
    with ⟨u,v,w⟩ hv hp' hc' hd hu hv'
  let a := g (c u,c w)
  let b := g (c v,c w)
  have hd' : dist u v ≤ dist u v ^ α := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge' (dist_nonneg (x := u) (y := v)) hd ha.le ha'
  have hg' : dist b a ≤ (L : ℝ) * 2 * dist u v ^ α := by
    rw [dist_comm,mul_assoc]
    apply (hl.dist_le_mul _ hu.1 _ hv'.1).trans
    rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg]
    exact mul_le_mul_of_nonneg_left (le_trans hc' (mul_le_mul_of_nonneg_left hd' (by norm_num)))
      L.coe_nonneg
  change dist (P v b) (P u a) ≤ _
  rw [add_mul,mul_assoc R,mul_right_comm K B]
  apply (dist_triangle _ (P v a) _).trans
  apply add_le_add
  · rw [dist_eq_norm,← map_sub]
    rw [dist_eq_norm] at hg'
    exact ((P v).le_opNorm _).trans (mul_le_mul hv hg' (norm_nonneg _) hR)
  · rw [dist_eq_norm]
    exact ((P v - P u).le_opNorm a).trans
      (mul_le_mul hp' hu.2 (norm_nonneg _) (by positivity))
namespace AnosovSplitting

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [RiemannianBundle (fun x : M => TangentSpace I x)]
    {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    [IsManifold I 1 M]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] (A : AnosovSplitting I f S U)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {log : ∀ x : M, M → TangentSpace I x}

/-- The stable projection matrix in a local orthonormal frame on S
and one fixed trivialization of the tangent bundle. -/
def HolderProjection (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Prop :=
  ∀ x : M, ∃ (e : ∀ y, S y ≃ₗᵢ[ℝ] E) (P : M → W →L[ℝ] E) (K α : ℝ),
    0 ≤ K ∧ 0 < α ∧ α ≤ 1 ∧
    (∀ᶠ y in 𝓝 x, ∀ v : TangentSpace I y, e y (A.proj y v) =
      P y ((trivializationAt W (TangentSpace I) x).continuousLinearMapAt ℝ y v)) ∧
    ∀ᶠ t : M × M in 𝓝 (x,x), ‖P t.2 - P t.1‖ ≤ K * dist t.1 t.2 ^ α

/-- A local C¹ coordinate formula suffices, independently of the
choice of frames used for the projection. -/
def SmoothLog (I : ModelWithCorners ℝ W H) [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    (log : ∀ x : M, M → TangentSpace I x) : Prop :=
  ∀ x : M, ∃ g : TangentSpace I x × TangentSpace I x → W,
    ContDiffAt ℝ 1 g (MetricSpeed.coord I x x,MetricSpeed.coord I x x) ∧
    ∀ᶠ t : M × M in 𝓝 (x,x),
      (trivializationAt W (TangentSpace I) x).continuousLinearMapAt ℝ t.1 (log t.1 t.2) =
        g (MetricSpeed.coord I x t.1,MetricSpeed.coord I x t.2)

theorem projectedLog_of_holder (h : A.HolderProjection E) (hl : SmoothLog I log) :
    A.ProjectedLog E log := by
  intro x
  obtain ⟨e,P,K,α,hk,ha,ha',hp,hu⟩ := h x
  obtain ⟨g,hg,ht⟩ := hl x
  have hc : ContinuousAt (MetricSpeed.coord I x) x :=
    (MetricSpeed.frame I x).continuous.continuousAt.comp
      (mdifferentiableAt_extChartAt (I := I) (mem_chart_source H x)).continuousAt
  obtain ⟨C,hC,he⟩ := evaluate_holder hc
    ((MetricSpeed.secants I x (k := 2) (by norm_num)).mono fun _ hz => hz.2)
    hg hk ha ha' hu
  refine ⟨e,C,α,hC,ha,?_⟩
  have hxz : Tendsto (fun t : M × M × M => (t.1,t.2.2))
      (𝓝 (x,x,x)) (𝓝 (x,x)) := (continuous_fst.prodMk continuous_snd.snd).tendsto _
  have hyz : Tendsto (fun t : M × M × M => t.2) (𝓝 (x,x,x)) (𝓝 (x,x)) :=
    continuous_snd.tendsto _
  have hxy : ∀ᶠ y : M × M in 𝓝 (x,x),
      e y.1 (A.proj y.1 (log y.1 y.2)) =
        P y.1 (g (MetricSpeed.coord I x y.1,MetricSpeed.coord I x y.2)) := by
    filter_upwards [ht,(continuous_fst.tendsto (x,x)).eventually hp] with y hy hP
    rw [hP,hy]
  filter_upwards [he,hxz.eventually hxy,hyz.eventually hxy] with t ht' h₁ h₂
  rwa [h₁,h₂]

end AnosovSplitting
end OneSided
