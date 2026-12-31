module

public import OneSided.BundleHolderLocal
public import OneSided.MetricSpeed

/-!
# From manifold differentiability to two-point metric estimates

The convex model range is enough to apply the mean value theorem.
The source may therefore include points in the boundary of a chart.
-/

@[expose] public section
open Manifold Bundle Function Filter Topology Set
namespace OneSided.BundleHolder

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsManifold I 1 M] [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] {x : M}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option backward.isDefEq.respectTransparency false in
theorem chart_lip (I : ModelWithCorners ℝ W H)
    [RiemannianBundle (fun x : M => TangentSpace I x)] [IsManifold I 1 M]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] (x : M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : M × M in 𝓝 (x,x),
      dist (extChartAt I x t.1) (extChartAt I x t.2) ≤ C * dist t.1 t.2 := by
  let T := trivializationAt W (TangentSpace I) x
  let B := T.continuousLinearMapAt ℝ x
  have he (y) : B (MetricSpeed.coord I x y) = extChartAt I x y :=
    T.continuousLinearMapAt_symmL (FiberBundle.mem_baseSet_trivializationAt' _) _
  refine ⟨‖B‖*2,by positivity,?_⟩
  filter_upwards [MetricSpeed.secants I x one_lt_two] with t h
  rw [← he t.1,← he t.2,mul_assoc]
  apply (B.lipschitzWith.dist_le_mul _ _).trans
  exact mul_le_mul_of_nonneg_left h.2 (norm_nonneg _)

theorem vector_lip {g : M → E} (hg : ContMDiffAt I 𝓘(ℝ,E) 1 g x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : M × M in 𝓝 (x,x),
      dist (g t.1) (g t.2) ≤ C * dist t.1 t.2 := by
  rw [contMDiffAt_iff_source,contMDiffWithinAt_iff_contDiffWithinAt] at hg
  obtain ⟨A,s,hs,ha⟩ := hg.exists_lipschitzOnWith I.convex_range
  have hm := extChartAt_preimage_mem_nhds_of_mem_nhdsWithin (mem_extChartAt_source x) hs
  obtain ⟨B,hB,hb⟩ := chart_lip I x
  refine ⟨A*B,by positivity,?_⟩
  have he : (extChartAt I x).source ∈ 𝓝 x := extChartAt_source_mem_nhds x
  filter_upwards [prod_mem_nhds hm hm,prod_mem_nhds he he,hb] with t ht hu hv
  have h := ha.dist_le_mul _ ht.1 _ ht.2
  rw [comp_apply,comp_apply,(extChartAt I x).left_inv hu.1,(extChartAt I x).left_inv hu.2] at h
  exact h.trans ((mul_le_mul_of_nonneg_left hv A.coe_nonneg).trans_eq (mul_assoc _ _ _).symm)


theorem manifold_lip {g : M → M} (hg : ContMDiffAt I I 1 g x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : M × M in 𝓝 (x,x),
      dist (g t.1) (g t.2) ≤ C * dist t.1 t.2 := by
  have hv : ContMDiffAt I 𝓘(ℝ,TangentSpace I (g x)) 1 (MetricSpeed.coord I (g x) ∘ g) x :=
    ((MetricSpeed.frame I (g x)).contMDiff.contMDiffAt.comp (g x)
      contMDiffAt_extChartAt).comp x hg
  obtain ⟨C,hC,h⟩ := vector_lip hv
  have ht : Tendsto (fun t : M × M => (g t.1,g t.2)) (𝓝 (x,x)) (𝓝 (g x,g x)) :=
    hg.continuousAt.tendsto.prodMap_nhds hg.continuousAt.tendsto
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [ht.eventually (MetricSpeed.secants I (g x) one_lt_two),h] with t ha hb
  rw [mul_assoc]
  exact ha.1.trans (mul_le_mul_of_nonneg_left hb (by norm_num))

end OneSided.BundleHolder
