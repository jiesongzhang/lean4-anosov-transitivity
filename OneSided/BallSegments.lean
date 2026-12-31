module

public import OneSided.BallSlope
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.Normed.Affine.AddTorsor

/-!
# Integrating an intermediate point of a segment

For any fixed interpolation parameter, at least one endpoint has
coefficient at least a half. Integrating that endpoint first costs at
most two to the dimension in the change of variables.
-/

@[expose] public section
open Metric Set MeasureTheory Module Function
open scoped NNReal Pointwise
namespace OneSided.BallPoincare

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
  [μ.IsAddHaarMeasure] {x : E} {r : ℝ}

theorem integrable_ball {f : E → ℝ} (hf : Continuous f) :
    IntegrableOn f (ball x r) μ := by
  let _ := FiniteDimensional.proper ℝ E
  exact (hf.continuousOn.integrableOn_compact (isCompact_closedBall x r)).mono_set
    ball_subset_closedBall

theorem integrable_pair {f : E × E → ℝ} (hf : Continuous f) :
    IntegrableOn f (ball x r ×ˢ ball x r) (μ.prod μ) := by
  let _ := FiniteDimensional.proper ℝ E
  have hc := (isCompact_closedBall x r).prod (isCompact_closedBall x r)
  exact (hf.continuousOn.integrableOn_compact hc).mono_set
    (Set.prod_mono ball_subset_closedBall ball_subset_closedBall)

theorem affine_bound {u : E → ℝ} (hu : Continuous u) (hn : ∀ z, 0 ≤ u z)
    {a : ℝ} (ha : 1/2 ≤ a) (b : E)
    (hs : MapsTo (fun z => a • z + b) (ball x r) (ball x r)) :
    (∫ z in ball x r, u (a • z + b) ∂μ) ≤
      2 ^ finrank ℝ E * ∫ z in ball x r, u z ∂μ := by
  have hp : 0 < a := lt_of_lt_of_le (by norm_num) ha
  have hsub : (fun z => z+b) '' (a • ball x r) ⊆ ball x r := by
    rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact hs hz
  have hinv : a⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ hp]
    linarith only [ha]
  rw [Measure.setIntegral_comp_smul_of_pos μ (fun z => u (z+b)) _ hp,
    ← (measurePreserving_add_right μ b).setIntegral_image_emb
      (MeasurableEquiv.addRight b).measurableEmbedding u,smul_eq_mul,← inv_pow]
  apply mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr hp.le) hinv _)
  · exact setIntegral_mono_set (integrable_ball μ hu) (Filter.Eventually.of_forall hn)
      (Filter.Eventually.of_forall hsub)
  · exact integral_nonneg hn
  · positivity

noncomputable def atTime (u : E → ℝ) (t : ℝ) (z : E × E) :=
  u (AffineMap.lineMap z.1 z.2 t)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem cont_time {u : E → ℝ} (hu : Continuous u) (t : ℝ) :
    Continuous (atTime u t) := by
  change Continuous (fun z : E × E => u (AffineMap.lineMap z.1 z.2 t))
  simp only [AffineMap.lineMap_apply_module]
  exact hu.comp ((continuous_const.smul continuous_fst).add
    (continuous_const.smul continuous_snd))

theorem integral_pair {f : E × E → ℝ} (hf : Continuous f) (x : E) (r : ℝ) :
    (∫ p in ball x r ×ˢ ball x r, f p ∂μ.prod μ) =
      ∫ z in ball x r, ∫ w in ball x r, f (z,w) ∂μ ∂μ :=
  setIntegral_prod f (integrable_pair μ hf)

theorem integral_pair_swap {f : E × E → ℝ} (hf : Continuous f) (x : E) (r : ℝ) :
    (∫ p in ball x r ×ˢ ball x r, f p ∂μ.prod μ) =
      ∫ w in ball x r, ∫ z in ball x r, f (z,w) ∂μ ∂μ := by
  rw [integral_pair μ hf]
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  exact integrable_pair μ hf

theorem integral_time {u : E → ℝ} (hu : Continuous u) (hn : ∀ z, 0 ≤ u z)
    (x : E) (r : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (∫ z in ball x r ×ˢ ball x r, atTime u t z ∂μ.prod μ) ≤
      μ.real (ball x r) * (2 ^ finrank ℝ E * ∫ z in ball x r, u z ∂μ) := by
  let D := ball x r
  let W := 2 ^ finrank ℝ E * ∫ z in D, u z ∂μ
  have hc := cont_time hu t
  have hW : (∫ _ in D, W ∂μ) = μ.real D * W := by rw [setIntegral_const,smul_eq_mul]
  change _ ≤ μ.real D * W
  rw [← hW]
  rcases le_total (1/2 : ℝ) t with h | h
  · rw [integral_pair μ hc]
    apply integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => hn _
    · exact integrable_ball μ continuous_const
    · filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      have hs (w : E) (hw : w ∈ D) := (convex_ball x r).lineMap_mem hz hw ht
      simp only [AffineMap.lineMap_apply_module] at hs
      have he := affine_bound μ hu hn h ((1-t) • z) (x := x) (r := r)
        (fun w hw => by simpa only [add_comm] using hs w hw)
      simpa only [atTime,AffineMap.lineMap_apply_module,add_comm,D,W] using he
  · rw [integral_pair_swap μ hc]
    apply integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => hn _
    · exact integrable_ball μ continuous_const
    · filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
      have hs (z : E) (hz : z ∈ D) := (convex_ball x r).lineMap_mem hz hw ht
      simp only [AffineMap.lineMap_apply_module] at hs
      simpa only [atTime,AffineMap.lineMap_apply_module,D,W] using
        affine_bound μ hu hn (show 1/2 ≤ 1-t by linarith only [h]) (t • w)
          (x := x) (r := r) hs

end OneSided.BallPoincare
