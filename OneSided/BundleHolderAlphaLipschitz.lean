module

public import OneSided.BundleMetricDistance

/-!
# An operator norm bound implies a global Riemannian Lipschitz bound

Compose each admissible path with the given map and compare its speed
pointwise. The estimate survives the infimum over paths, without any
assumption of geodesic completeness.
-/

@[expose] public section
open Manifold Bundle MeasureTheory Filter Topology Set
open scoped ENNReal NNReal
namespace OneSided.BundleMetric

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [TopologicalSpace M] [ChartedSpace H M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    {f : M → M} {K : ℝ≥0}

theorem riemannian_lipschitz (hf : ContMDiff I I 1 f) (hK : 0 < K)
    (h : ∀ x v, ‖mfderiv I I f x v‖ ≤ (K : ℝ) * ‖v‖) (x y : M) :
    riemannianEDist I (f x) (f y) ≤ K * riemannianEDist I x y := by
  have h₀ : (K : ℝ≥0∞) ≠ 0 := (ENNReal.coe_pos.mpr hK).ne'
  rw [riemannianEDist_def I x y]
  simp only [ENNReal.mul_iInf_of_ne h₀ ENNReal.coe_ne_top,le_iInf_iff]
  intro γ hγ
  let η : Path (f x) (f y) := γ.map hf.continuous
  have hη : CMDiff 1 η := hf.comp hγ
  have he : riemannianEDist I (f x) (f y) ≤ ∫⁻ t, ‖mfderiv% η t 1‖ₑ := by
    rw [riemannianEDist_def]
    exact iInf₂_le η hη
  apply he.trans
  rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply lintegral_mono
  intro t
  have hc := mfderiv_comp_apply t (hf.mdifferentiable one_ne_zero (γ t))
    (hγ.mdifferentiable one_ne_zero t) 1
  change mfderiv% η t 1 = _ at hc
  change ‖mfderiv% η t 1‖ₑ ≤ (K : ℝ≥0∞) * ‖mfderiv% γ t 1‖ₑ
  rw [hc]
  have hn := h (γ t) (mfderiv% γ t 1)
  simp only [eNorm, nnNorm]
  exact_mod_cast hn


theorem no_surjective_contraction {X : Type*} [MetricSpace X] [CompactSpace X] [Nontrivial X]
    {g : X → X} (hs : Function.Surjective g) (hk : K < 1)
    (h : ∀ x y, edist (g x) (g y) ≤ (K : ℝ≥0∞)*edist x y) : False := by
  obtain ⟨⟨x,y⟩,_,hm⟩ := isCompact_univ.exists_isMaxOn
    (Set.univ_nonempty : (Set.univ : Set (X × X)).Nonempty)
    (continuous_fst.dist continuous_snd).continuousOn
  have hmax (u v : X) : dist u v ≤ dist x y := hm (mem_univ (u,v))
  obtain ⟨a,b,hab⟩ := exists_pair_ne X
  have hd := (dist_pos.mpr hab).trans_le (hmax a b)
  obtain ⟨u,rfl⟩ := hs x
  obtain ⟨v,rfl⟩ := hs y
  have H := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top (edist_ne_top _ _))
    (h u v)
  rw [ENNReal.toReal_mul,ENNReal.coe_toReal,← dist_edist,← dist_edist] at H
  exact (lt_irrefl _ ((H.trans (mul_le_mul_of_nonneg_left (hmax u v) K.coe_nonneg)).trans_lt
    (mul_lt_of_lt_one_left hd (NNReal.coe_lt_one.mpr hk))))

variable [IsManifold I 1 M]
    [R : IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [T3Space M] [PreconnectedSpace M] [CompactSpace M] [Nontrivial M]

theorem no_uniform_shrink (hf : ContMDiff I I 1 f) (hs : Function.Surjective f)
    (hK : 0 < K) (hk : K < 1)
    (h : ∀ x v, ‖mfderiv I I f x v‖ ≤ (K : ℝ) * ‖v‖) : False := by
  let _ : MetricSpace M := pathMetric (I := I) (M := M) (R := inferInstance) R
  exact no_surjective_contraction hs hk (riemannian_lipschitz hf hK h)

end OneSided.BundleMetric
