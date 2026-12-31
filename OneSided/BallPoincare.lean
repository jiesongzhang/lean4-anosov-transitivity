module

public import OneSided.BallSegments
public import Mathlib.MeasureTheory.Integral.Average

/-!
# Mean oscillation of a Lipschitz function on a normed-space ball

Equal subdivisions and Haar measure give an explicit L¹ Poincaré
inequality, with constant 2^(d+1) for the radius normalization.
-/

@[expose] public section
open Metric Set MeasureTheory Module Function Filter
open scoped NNReal Topology
namespace OneSided.BallPoincare

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → ℝ} {K : ℝ≥0} {x : E} {r : ℝ}

private theorem steps (hf : LipschitzWith K f) (hr : 0 < r)
    {n : ℕ} (hn : 0 < n) {z w : E} (hz : z ∈ ball x r) (hw : w ∈ ball x r) :
    dist (f z) (f w) ≤ (2*r/n) * ∑ i ∈ Finset.range n,
      atTime (oscillation f (2*r/n)) ((i : ℝ)/n) (z,w) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let p (i : ℕ) := AffineMap.lineMap z w ((i : ℝ)/n)
  have h₀ : p 0 = z := by simp [p]
  have hend : p n = w := by simp [p,hn'.ne']
  have h := dist_le_range_sum_dist (fun i => f (p i)) n
  rw [h₀,hend] at h
  rw [Finset.mul_sum]
  apply h.trans
  refine Finset.sum_le_sum fun i _ => ?_
  have hd : dist z w ≤ 2*r := (dist_triangle_right _ _ x).trans
    ((add_le_add (mem_ball.mp hz).le (mem_ball.mp hw).le).trans_eq (two_mul _).symm)
  have hstep : dist (p (i+1)) (p i) ≤ 2*r/n := by
    dsimp only [p]
    rw [dist_lineMap_lineMap,Real.dist_eq,Nat.cast_succ,← sub_div,add_sub_cancel_left,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / n),one_div,div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hd (by positivity)
  rw [dist_comm]
  exact diff_le hf (by positivity) hstep

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
  [μ.IsAddHaarMeasure]

theorem discrete (hf : LipschitzWith K f) (x : E) (hr : 0 < r) {n : ℕ} (hn : 0 < n) :
    (∫ p in ball x r ×ˢ ball x r, dist (f p.1) (f p.2) ∂μ.prod μ) ≤
      μ.real (ball x r) * (2 ^ (finrank ℝ E + 1) * r) *
        ∫ y in ball x r, oscillation f (2*r/n) y ∂μ := by
  let t (i : ℕ) := (i : ℝ)/n
  let D := ball x r
  let δ := 2*r/n
  let u := oscillation f δ
  let F (i : ℕ) := atTime u (t i)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hd : 0 < δ := by unfold δ; positivity
  have hc : Continuous u := osc_continuous hf _
  have hi (i : ℕ) (_ : i ∈ Finset.range n) : IntegrableOn (F i) (D ×ˢ D) (μ.prod μ) :=
    integrable_pair μ (cont_time hc _)
  have hi' : IntegrableOn (fun p => ∑ i ∈ Finset.range n, F i p) (D ×ˢ D) (μ.prod μ) :=
    integrable_finsetSum _ hi
  have hl (i : ℕ) (h : i ∈ Finset.range n) : t i ∈ Icc 0 1 :=
    ⟨div_nonneg (by positivity) hn'.le, (div_le_one hn').mpr
      (by exact_mod_cast (Finset.mem_range.mp h).le)⟩
  have hm : (∫ p in D ×ˢ D, dist (f p.1) (f p.2) ∂μ.prod μ) ≤
      ∫ p in D ×ˢ D, δ * ∑ i ∈ Finset.range n, F i p ∂μ.prod μ :=
    setIntegral_mono_on (integrable_pair μ ((hf.continuous.comp continuous_fst).dist
      (hf.continuous.comp continuous_snd))) (hi'.const_mul δ)
      (measurableSet_ball.prod measurableSet_ball) (fun p hp => steps hf hr hn hp.1 hp.2)
  rw [integral_const_mul, integral_finsetSum _ hi] at hm
  apply hm.trans
  apply (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i hi =>
    integral_time μ hc (osc_nonneg hf hd) x r (hl i hi))) hd.le).trans
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,pow_succ]
  change 2*r/(n:ℝ) * (n * (μ.real D * (2 ^ finrank ℝ E * ∫ y in D, u y ∂μ))) ≤
    μ.real D * (2 ^ finrank ℝ E * 2 * r) * ∫ y in D, u y ∂μ
  exact le_of_eq (by field_simp)

theorem mean (hf : LipschitzWith K f) (x : E) {r : ℝ} (hr : 0 < r) :
    (∫ y in ball x r, |f y - (⨍ z in ball x r, f z ∂μ)| ∂μ) ≤
      (2:ℝ)^(finrank ℝ E + 1) * r * ∫ y in ball x r, ‖fderiv ℝ f y‖ ∂μ := by
  let _ := FiniteDimensional.proper ℝ E
  let D := ball x r
  have ht : Tendsto (fun n : ℕ => 2*r/((n+1 : ℕ) : ℝ)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [Nat.cast_add,Nat.cast_one,div_eq_mul_inv,mul_one,one_mul,mul_zero] using
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2*r)
    · exact Eventually.of_forall fun _ => by change 0 < _; positivity
  apply integral_osc_le μ hf x r ht (by positivity)
  intro n
  have hp : 0 < μ.real D := ENNReal.toReal_pos
    (measure_ball_pos μ x hr).ne' measure_ball_lt_top.ne
  have hf' := integrable_ball (x := x) (r := r) μ hf.continuous
  have hd := discrete μ hf x hr (Nat.succ_pos n)
  have hc : Continuous (fun p : E × E => dist (f p.1) (f p.2)) :=
    (hf.continuous.comp continuous_fst).dist (hf.continuous.comp continuous_snd)
  rw [integral_pair μ hc,mul_assoc (μ.real _)] at hd
  have hpair : Integrable (uncurry (fun y z => dist (f y) (f z)))
      ((μ.restrict D).prod (μ.restrict D)) := by
    rw [Measure.prod_restrict]
    exact integrable_pair μ hc
  have hm : IsFiniteMeasure (μ.restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  apply le_of_mul_le_mul_left _ hp
  apply le_trans _ hd
  rw [← integral_const_mul]
  apply integral_mono
  · exact (integrable_ball μ (hf.continuous.sub continuous_const).abs).const_mul _
  · exact hpair.integral_prod_left
  intro y
  have h₀ := norm_integral_le_integral_norm (μ := μ.restrict D) (fun z => f y - f z)
  rw [integral_sub (integrable_const _) hf',integral_const,
    ← measure_smul_average (μ.restrict D) f,← smul_sub, norm_smul,Real.norm_of_nonneg
      measureReal_nonneg] at h₀
  simpa only [Measure.real,Measure.restrict_apply_univ,Real.norm_eq_abs,Real.dist_eq,D] using h₀

end OneSided.BallPoincare
