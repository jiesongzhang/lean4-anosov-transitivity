module

public import OneSided.MetricSpeed
public import OneSided.ManifoldStable
public import OneSided.ChartLower

/-!
# Recovering the tangent norms from ambient metric estimates

Apply the Riemannian speed formula to lines in the original chart.
The horizontal tangent norm is exact. The lower estimate for all
directions only has to be uniform up to a single multiplicative factor.
-/

@[expose] public section

open Bundle Function Manifold Topology Filter Metric Module Set

namespace OneSided.BlockCharts

variable {W H M E V : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsManifold I 1 M] [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : M ≃ₜ M} (B : BlockCharts f E V)
    (hc : ∀ x, MDifferentiableAt 𝓘(ℝ, E × V) I (B.φ x) 0)

omit [IsManifold I 1 M] [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
  [IsRiemannianManifold I M] in
private theorem cast_norm {x y : M} (h : x = y) (v : TangentSpace I x) :
    ‖tangentSpaceCast I x y v‖ = ‖v‖ := by subst y; rfl

include hc

theorem speed (x : M) (v : E × V) :
    Tendsto (fun t : ℝ => dist (B.φ x (t • v)) (B.φ x 0) / |t|) (𝓝[≠] 0)
      (𝓝 ‖B.tangent I x v‖) := by
  let L := ContinuousLinearMap.toSpanSingleton ℝ v
  have hL : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E × V) L 0 L :=
    hasMFDerivAt_iff_hasFDerivAt.mpr L.hasFDerivAt
  have ht : MDifferentiableAt 𝓘(ℝ, E × V) I (B.φ x) (L 0) := by rw [map_zero]; exact hc x
  have h := MetricSpeed.speed I (ht.comp 0 hL.mdifferentiableAt)
  rw [mfderiv_comp_apply 0 ht hL.mdifferentiableAt,hL.mfderiv] at h
  have e : L 1 = v := one_smul ℝ v
  unfold tangent
  rw [cast_norm (B.center x)]
  change Tendsto (fun t : ℝ => dist (B.φ x (L t)) (B.φ x (L 0)) / |t|) _
    (𝓝 ‖mfderiv 𝓘(ℝ, E × V) I (B.φ x) (L 0) (L 1)‖) at h
  have h₀ := congrArg (fun z => ‖mfderiv 𝓘(ℝ, E × V) I (B.φ x) z v‖) (map_zero L)
  erw [e,h₀,map_zero] at h
  exact h

omit hc in
private theorem squeeze {a b : ℝ} (h : ∀ k : ℝ, 1 < k → a ≤ k*b) : a ≤ b := by
  have hl : Tendsto (fun k : ℝ => k*b) (𝓝[>] 1) (𝓝 b) := by
    simpa only [one_mul] using
      (show Tendsto (fun k : ℝ => k) (𝓝[>] 1) (𝓝 1) from nhdsWithin_le_nhds).mul_const b
  exact ge_of_tendsto hl (eventually_mem_nhdsWithin.mono h)

theorem horizontal_norm (hm : B.HorizontalMetric) : B.HorizontalNorm I := by
  intro x u
  have h := B.speed hc x (u,0)
  have both (k : ℝ) (hk : 1 < k) :
      ‖B.tangent I x (u,0)‖ ≤ k * ‖u‖ ∧ ‖u‖ ≤ k * ‖B.tangent I x (u,0)‖ := by
    have ht : Tendsto (fun t : ℝ => (t • u,(0:E),(0:V))) (𝓝[≠] 0) (𝓝 (0,0,0)) := by
      have hl : Tendsto (fun t : ℝ => t • u) (𝓝[≠] 0) (𝓝 0) := by
        simpa using (show Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) from
          nhdsWithin_le_nhds).smul_const u
      exact hl.prodMk_nhds tendsto_const_nhds
    have he : ∀ᶠ t : ℝ in 𝓝[≠] 0,
        dist (B.φ x (t • (u,(0:V)))) (B.φ x 0) / |t| ≤ k * ‖u‖ ∧
        ‖u‖ ≤ k * (dist (B.φ x (t • (u,(0:V)))) (B.φ x 0) / |t|) := by
      filter_upwards [ht.eventually (hm x k hk),self_mem_nhdsWithin] with t h₁ ht'
      have hp := abs_pos.mpr (show t ≠ 0 from ht')
      simp only [dist_zero_right,norm_smul,Real.norm_eq_abs] at h₁
      rw [div_le_iff₀ hp,← mul_div_assoc,le_div_iff₀ hp,Prod.smul_mk,smul_zero]
      exact ⟨h₁.1.trans_eq (by ring),(mul_comm _ _).trans_le h₁.2⟩
    exact ⟨le_of_tendsto h (he.mono fun _ hu => hu.1),
      ge_of_tendsto (h.const_mul k) (he.mono fun _ hu => hu.2)⟩
  exact le_antisymm (squeeze fun k hk => (both k hk).1) (squeeze fun k hk => (both k hk).2)

variable [CompactSpace M]

theorem tangent_lower (m : B.UniformHorizontalMetric) :
    ∃ K > (0 : ℝ), ∀ x v, ‖v‖ ≤ K * ‖B.tangent I x v‖ := by
  obtain ⟨r,hr,K,hK,hl⟩ := m.chart_lower
  refine ⟨K,hK,fun x v => ?_⟩
  have ht : Tendsto (fun t : ℝ => t • v) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) from
      nhdsWithin_le_nhds).smul_const v
  apply ge_of_tendsto ((B.speed hc x v).const_mul K)
  filter_upwards [ht.eventually (ball_mem_nhds _ hr),self_mem_nhdsWithin] with t ht' ht₀
  have hp := abs_pos.mpr (show t ≠ 0 from ht₀)
  have hh := hl x (t • v) 0 (mem_closedBall_zero_iff.mp (ball_subset_closedBall ht'))
    (norm_zero.trans_le hr.le)
  rw [dist_zero_right,norm_smul,Real.norm_eq_abs] at hh
  rw [← mul_div_assoc,le_div_iff₀ hp,mul_comm]
  exact hh

omit hc [CompactSpace M] [IsManifold I 1 M] [IsContinuousRiemannianBundle W
      (fun x : M => TangentSpace I x)] [IsRiemannianManifold I M] in
theorem tangent_surj [FiniteDimensional ℝ W] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    (hd : finrank ℝ E + finrank ℝ V = finrank ℝ W)
    {K : ℝ} (hb : ∀ x v, ‖v‖ ≤ K * ‖B.tangent I x v‖) (x : M) :
    Surjective (B.tangent I x) := by
  let L : E × V →ₗ[ℝ] W := (mfderiv 𝓘(ℝ, E × V) I (B.φ x) 0).toLinearMap
  change Surjective L
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show finrank ℝ (E × V) = finrank ℝ W from (finrank_prod).trans hd)).mp
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  have he : B.tangent I x v = 0 := hv
  have hu := hb x v
  rw [he,norm_zero,mul_zero] at hu
  exact norm_eq_zero.mp (le_antisymm hu (norm_nonneg v))

end OneSided.BlockCharts
