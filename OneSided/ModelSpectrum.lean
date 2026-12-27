module

public import OneSided.Equation11
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# Stable spectrum of the algebraic model

The distortion concerns the original cocycle. The translations act on a
second space, the model stable group. No derivative of the conjugacy occurs.

The inputs to Proposition 8.2 are specified in `ModelComparison`. In
particular the analytic estimates (8.2)–(8.5) and the volume scaling are
inputs. The separation argument, integral lower bound, exponential rate
comparison and equality of the rates with multiplicity are proved here.
Separate lemmas construct (8.4) from contraction of averaging balls and
derive (8.2) from the local comparison, volume and integrability hypotheses.
-/

@[expose] public section

namespace OneSided

open MeasureTheory Filter Set Real Metric
open scoped Topology ENNReal

variable {d : ℕ} {a : ℝ} {rates : Fin d → ℝ}

/-- Compare the Jacobian growth with the cost of one slow translation.
Only an eventual upper bound at each positive tolerance is needed. -/
theorem translation_rate_bound {K length : ℕ → ℝ} {V A h : ℝ}
    (hK : ∀ n, 0 < K n)
    (hlim : Tendsto (fun n : ℕ => log (K n) / (n : ℝ)) atTop (𝓝 0))
    (hV : 0 < V) (hA : 0 < A) (ha : 0 ≤ a)
    (hlen : ∀ n, 0 ≤ length n)
    (hslow : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      length n ≤ exp ((a + δ) * n))
    (hcomp : ∀ᶠ n : ℕ in atTop,
      exp (h * n) * V ≤ A * (1 + length n) ^ d * K n ^ (d - 1)) :
    h ≤ (d : ℝ) * a := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let δ := ε / ((d : ℝ) + 1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδeq : ((d : ℝ) + 1) * δ = ε := mul_div_cancel₀ _ (by positivity)
  have hfinal : (d : ℝ) * (a + δ) ≤ d * a + ε := by linarith only [hδeq, hδ]
  apply le_trans _ hfinal
  let B := log A + d * log 2 - log V
  have hB : Tendsto (fun n : ℕ => B / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => B / (n : ℝ) + ((d - 1 : ℕ) : ℝ) *
      (log (K n) / (n : ℝ)) + d * (a + δ)) atTop (𝓝 ((d : ℝ) * (a + δ))) := by
    simpa only [mul_zero, add_zero, zero_add] using
      (hB.add (hlim.const_mul ((d - 1 : ℕ) : ℝ))).add_const ((d : ℝ) * (a + δ))
  apply ge_of_tendsto ht
  filter_upwards [hcomp, hslow δ hδ, eventually_gt_atTop 0] with n hn hs hpos
  have hn' : 0 < (n : ℝ) := by positivity
  have hp := hK n
  have ht' : 0 < 1 + length n := by have := hlen n; positivity
  have hlog := log_le_log (mul_pos (exp_pos _) hV) hn
  rw [log_mul (exp_pos _).ne' hV.ne', log_exp, log_mul (by positivity) (by positivity),
    log_mul hA.ne' (by positivity), log_pow, log_pow] at hlog
  have hu : log (1 + length n) ≤ log 2 + (a + δ) * n := by
    have hl : 1 ≤ exp ((a + δ) * n) := one_le_exp_iff.mpr (by positivity)
    have hu' := log_le_log ht'
      (show 1 + length n ≤ 2 * exp ((a + δ) * n) by linarith only [hl, hs])
    rwa [log_mul (by positivity) (exp_pos _).ne', log_exp] at hu'
  rw [← mul_div_assoc, ← add_div]
  apply sub_le_iff_le_add.mp
  apply (le_div_iff₀ hn').mpr
  unfold B
  linarith only [hlog, mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg d)]

/-- The rates are logarithms of the inverse stable moduli, with
multiplicity. The comparison vector has upper growth rate `a`, a lower
bound on all these rates. The function `U n` models the average of the
pulled-back cutoff, and `energy n` its critical energy on the original
leaf. The constant `A` already incorporates the power in (8.2). -/
structure ModelComparison (G : Type*) [Group G] [MetricSpace G] [MeasurableSpace G]
    (K : ℕ → ℝ) {d : ℕ} (rates : Fin d → ℝ) (a : ℝ) where
  positive : 0 < a
  least : ∀ i, a ≤ rates i
  L : G ≃* G
  measurable : Measurable L
  μ : Measure G
  r : ℝ
  R : ℝ
  radii : 0 < r ∧ r < R
  mass : 0 < μ.real (ball 1 r)
  jacobian : ∀ n : ℕ, μ.real (L^[n] ⁻¹' ball 1 r) =
    exp ((∑ i, rates i) * n) * μ.real (ball 1 r)
  U : ℕ → G → ℝ
  cutoff : ∀ᶠ n : ℕ in atTop, (∀ v, L^[n] v ∈ ball 1 r → U n v = 1) ∧
    (∀ v, U n v ≠ 0 → L^[n] v ∈ ball 1 R)
  w : G
  far : 2 * R < dist 1 w
  slow : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
    dist 1 (L.symm^[n] w) ≤ exp ((a + δ) * n)
  energy : ℕ → ℝ
  E₀ : ℝ
  cost_pos : 0 < E₀
  cost : ∀ n, energy n ≤ K n ^ (d - 1) * E₀
  A : ℝ
  constant_pos : 0 < A
  integrable : ∀ n u, Integrable (fun v => |U n (v * u) - U n v| ^ d) μ
  translate : ∀ n u, (∫ v, |U n (v * u) - U n v| ^ d ∂μ) ≤
    A * (1 + dist 1 u) ^ d * energy n

variable {G : Type*} [Group G] [MetricSpace G] [IsIsometricSMul G G]

/-- The support of the translated function is disjoint from the original
outer ball pulled back by `L^[n]`. Left invariance of the metric suffices. -/
theorem translated_cutoff_zero (L : G ≃* G) {n : ℕ} {R : ℝ} {w v : G} {u : G → ℝ}
    (hfar : 2 * R < dist 1 w)
    (hsupp : ∀ z, u z ≠ 0 → L^[n] z ∈ ball 1 R)
    (hv : L^[n] v ∈ ball 1 R) :
    u (v * L.symm^[n] w) = 0 := by
  by_contra hne
  have hinv : Function.LeftInverse L L.symm := L.apply_symm_apply
  have hright := hsupp _ hne
  rw [iterate_map_mul, hinv.iterate n w, mem_ball] at hright
  have he : dist (L^[n] v) (L^[n] v * w) = dist 1 w := by
    simpa only [mul_one] using dist_mul_left (L^[n] v) 1 w
  have htri := dist_triangle_right (L^[n] v) (L^[n] v * w) 1
  rw [he] at htri
  exact hfar.not_ge (htri.trans (by linarith only [mem_ball.mp hv, hright]))

variable [MeasurableSpace G] [OpensMeasurableSpace G]

namespace ModelComparison

variable {K : ℕ → ℝ} (T : ModelComparison G K rates a)

/-- On the pulled-back inner ball the difference has absolute value one.
Integrating there gives precisely the Jacobian growth lower bound. -/
theorem translation_lower : ∀ᶠ n : ℕ in atTop,
    exp ((∑ i, rates i) * n) * T.μ.real (ball 1 T.r) ≤
      ∫ v, |T.U n (v * T.L.symm^[n] T.w) - T.U n v| ^ d ∂T.μ := by
  filter_upwards [T.cutoff] with n hn
  let S := T.L^[n] ⁻¹' ball 1 T.r
  let F : G → ℝ := fun v => |T.U n (v * T.L.symm^[n] T.w) - T.U n v| ^ d
  have hS : MeasurableSet S := (T.measurable.iterate n) measurableSet_ball
  have hF : EqOn F (fun _ => (1 : ℝ)) S := by
    intro v hv
    have hzero := translated_cutoff_zero T.L T.far hn.2
      (v := v) (ball_subset_ball T.radii.2.le hv)
    simp only [F, hzero, hn.1 v hv, zero_sub, abs_neg, abs_one, one_pow]
  rw [← T.jacobian n]
  calc
    _ = ∫ _v in S, (1 : ℝ) ∂T.μ := by rw [setIntegral_const, smul_eq_mul, mul_one]
    _ = ∫ v in S, F v ∂T.μ := (setIntegral_congr_fun hS hF).symm
    _ ≤ ∫ v, F v ∂T.μ := setIntegral_le_integral (T.integrable n _)
      (.of_forall fun _ => pow_nonneg (abs_nonneg _) _)

include T in
/-- Combining the integral estimate and energy bound gives the entropy
inequality before any use of the minimum property of the exponent. -/
theorem sum_le (hK : ∀ n, 0 < K n)
    (hlim : Tendsto (fun n : ℕ => log (K n) / (n : ℝ)) atTop (𝓝 0)) :
    ∑ i, rates i ≤ (d : ℝ) * a := by
  apply translation_rate_bound hK hlim T.mass (mul_pos T.constant_pos T.cost_pos)
    T.positive.le (fun _ => dist_nonneg) T.slow
  filter_upwards [T.translation_lower] with n hn
  refine (hn.trans (T.translate n _)).trans ?_
  have hA := T.constant_pos
  exact (mul_le_mul_of_nonneg_left (T.cost n) (by positivity)).trans_eq (by ring)

end ModelComparison

variable {M E : Type} [MetricSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompactSpace M] [Nonempty M] [Nontrivial E] {f : M → M}

/-- Proposition 8.2 for a model supplied with the comparison data.
The spectrum is listed with multiplicity and needs no ordering. -/
theorem model_spectrum_of_eq11 (C : Cocycle f E) (h : C.Equation11)
    (T : ModelComparison G C.Ks rates a) : ∀ i, rates i = a := by
  have hb := T.sum_le (fun n => zero_lt_one.trans_le (C.Ks_lower n)) h
  have hmin : ∀ i ∈ (Finset.univ : Finset (Fin d)), a ≤ rates i :=
    fun i _ => T.least i
  have heq : ∑ _i : Fin d, a = ∑ i, rates i := by
    apply le_antisymm (Finset.sum_le_sum hmin)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hb
  exact fun i => ((Finset.sum_eq_sum_iff_of_le hmin).mp heq i (Finset.mem_univ i)).symm

/-- Recover the common forward modulus from inverse logarithmic rates. -/
theorem model_modulus_of_eq11 (C : Cocycle f E) (h : C.Equation11)
    (T : ModelComparison G C.Ks rates a) (modulus : Fin d → ℝ)
    (hp : ∀ i, 0 < modulus i) (hr : ∀ i, rates i = log (modulus i)⁻¹) :
    0 < exp (-a) ∧ exp (-a) < 1 ∧ ∀ i, modulus i = exp (-a) := by
  refine ⟨exp_pos _, exp_lt_one_iff.mpr (neg_neg_of_pos T.positive), fun i => ?_⟩
  rw [← model_spectrum_of_eq11 C h T i, hr i, log_inv, neg_neg, exp_log (hp i)]

section Averages

variable {W : Type*} [MetricSpace W] [MeasurableSpace W] [OpensMeasurableSpace W]

/-- Average of the pulled-back cutoff over a ball of fixed intrinsic radius. -/
noncomputable def modelAverage (P : W ≃ₜ G) (F : W → W) (φ : W → ℝ)
    (ν : Measure W) (ℓ : ℝ) (n : ℕ) (v : G) : ℝ :=
  ⨍ x in ball (P.symm v) ℓ, φ (F^[n] x) ∂ν

omit [IsIsometricSMul G G] [MeasurableSpace G] [OpensMeasurableSpace G] in
/-- Construct the two radii in (8.4) for actual averages. We use continuity
of the inverse conjugacy at the identity and the forward bound in (8.1)
only at the center of the cutoff. -/
theorem model_average_cutoff (P : W ≃ₜ G) (F : W → W) (L : G ≃* G)
    (φ : W → ℝ) (ν : Measure W) {ℓ θ α B : ℝ}
    (hconj : Function.Semiconj P F L)
    (hθ : 0 ≤ θ) (hθ' : θ < 1)
    (hcontract : ∀ (n : ℕ) x y, dist (F^[n] x) (F^[n] y) ≤ θ ^ n * dist x y)
    (hball : ∀ x, ν (ball x ℓ) ≠ 0 ∧ ν (ball x ℓ) ≠ ∞)
    (hα : 0 < α) (hflat : ∀ x, dist x (P.symm 1) < α → φ x = 1)
    (hsupp : ∀ x, φ x ≠ 0 → dist x (P.symm 1) ≤ B)
    (hcoarse : ∃ b : ℝ, ∀ x, dist x (P.symm 1) ≤ B + 1 → dist (P x) 1 ≤ b) :
    ∃ r R : ℝ, 0 < r ∧ r < R ∧ ∀ᶠ n : ℕ in atTop,
      (∀ v, L^[n] v ∈ ball 1 r → modelAverage P F φ ν ℓ n v = 1) ∧
      (∀ v, modelAverage P F φ ν ℓ n v ≠ 0 → L^[n] v ∈ ball 1 R) := by
  obtain ⟨r, hr, hin⟩ := (Metric.continuousAt_iff.mp
    (P.symm.continuous.continuousAt (x := 1))) (α / 2) (half_pos hα)
  obtain ⟨b, hb⟩ := hcoarse
  refine ⟨r, max r b + 1, hr, ?_, ?_⟩
  · exact (le_max_left _ _).trans_lt (lt_add_one _)
  have hsize : Tendsto (fun n : ℕ => θ ^ n * ℓ) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ hθ').mul_const ℓ
  filter_upwards [hsize.eventually_lt_const (half_pos hα), hsize.eventually_lt_const zero_lt_one]
    with n hn hn'
  have hcenter (v : G) : P (F^[n] (P.symm v)) = L^[n] v := by
    rw [hconj.iterate_right n (P.symm v), P.apply_symm_apply]
  have hsmall (v : G) (x : W) (hx : x ∈ ball (P.symm v) ℓ) :
      dist (F^[n] x) (F^[n] (P.symm v)) ≤ θ ^ n * ℓ :=
    (hcontract _ _ _).trans (mul_le_mul_of_nonneg_left (mem_ball.mp hx).le (pow_nonneg hθ _))
  have hmean (v : G) (c : ℝ) (hc : ∀ x ∈ ball (P.symm v) ℓ, φ (F^[n] x) = c) :
      modelAverage P F φ ν ℓ n v = c := by
    unfold modelAverage
    exact (setAverage_congr_fun measurableSet_ball (.of_forall hc)).trans
      (setAverage_const (hball _).1 (hball _).2 c)
  constructor
  · intro v hv
    apply hmean v 1
    intro x hx
    have hnear := hin (mem_ball.mp hv)
    rw [← hcenter v, P.symm_apply_apply] at hnear
    apply hflat
    exact (dist_triangle _ _ _).trans_lt
      (by simpa only [add_halves] using add_lt_add ((hsmall v x hx).trans_lt hn) hnear)
  · intro v hv
    by_contra hout
    apply hv
    apply hmean v 0
    intro x hx
    by_contra hne
    apply hout
    rw [mem_ball, ← hcenter v]
    have hbound : dist (F^[n] (P.symm v)) (P.symm 1) ≤ B + 1 := by
      exact (dist_triangle _ (F^[n] x) _).trans (by
        rw [dist_comm _ (F^[n] x), add_comm B]
        exact add_le_add ((hsmall v x hx).trans hn'.le) (hsupp _ hne))
    exact ((hb _ hbound).trans (le_max_right _ _)).trans_lt (lt_add_one _)

end Averages

/-- The discrete power estimate for the successive differences in (8.2).
The power of the number of steps is exactly `d - 1`. -/
theorem difference_chain_pow (hd : 1 ≤ d) (f : ℕ → ℝ) (m : ℕ) :
    |f m - f 0| ^ d ≤ (m : ℝ) ^ (d - 1) *
      ∑ i ∈ Finset.range m, |f (i + 1) - f i| ^ d := by
  let g := fun i => f (i + 1) - f i
  have hc := Real.rpow_sum_le_const_mul_sum_rpow (Finset.range m) g
    (show 1 ≤ (d : ℝ) by exact_mod_cast hd)
  have he : (d : ℝ) - 1 = ((d - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hd, Nat.cast_one]
  simp only [Finset.card_range, he, Real.rpow_natCast] at hc
  have hsum : ∑ i ∈ Finset.range m, g i = f m - f 0 := Finset.sum_range_sub f m
  rw [← hsum]
  exact (pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs g _) d).trans hc

omit [OpensMeasurableSpace G] in
/-- Lemma 8.1, passage from the unit estimate to every translation. A
subdivision into unit steps is supplied by the caller. The constant `A`
is the unit-step bound on the integral, including the critical energy. -/
theorem translation_bound_of_unit [MeasurableMul G]
    (μ : Measure G) [μ.IsMulRightInvariant] (U : G → ℝ)
    (hd : 1 ≤ d) {A : ℝ} (hA : 0 ≤ A)
    (hint : ∀ u, Integrable (fun v => |U (v * u) - U v| ^ d) μ)
    (hunit : ∀ u, dist 1 u ≤ 1 → (∫ v, |U (v * u) - U v| ^ d ∂μ) ≤ A)
    (w : G) {m : ℕ} (c : ℕ → G) (h0 : c 0 = 1) (hm : c m = w)
    (hstep : ∀ i < m, dist (c i) (c (i + 1)) ≤ 1)
    (hsize : (m : ℝ) ≤ 1 + dist 1 w) :
    (∫ v, |U (v * w) - U v| ^ d ∂μ) ≤ A * (1 + dist 1 w) ^ d := by
  let δ (i : ℕ) := (c i)⁻¹ * c (i + 1)
  let D (u v : G) := |U (v * u) - U v| ^ d
  let F (i : ℕ) (v : G) := D (δ i) (v * c i)
  have hF (i : ℕ) (_ : i ∈ Finset.range m) : Integrable (F i) μ :=
    (measurePreserving_mul_right μ (c i)).integrable_comp_of_integrable (hint (δ i))
  have hδ (i : ℕ) (hi : i ∈ Finset.range m) : dist 1 (δ i) ≤ 1 := by
    rw [← dist_mul_left (c i) 1 (δ i), mul_one, show c i * δ i = c (i + 1) by
      simp only [δ, mul_inv_cancel_left]]
    exact hstep i (Finset.mem_range.mp hi)
  have hbound (i : ℕ) (hi : i ∈ Finset.range m) : (∫ v, F i v ∂μ) ≤ A :=
    (integral_mul_right_eq_self (μ := μ) (D (δ i)) (c i)).trans_le (hunit _ (hδ i hi))
  calc
    _ ≤ ∫ v, (m : ℝ) ^ (d - 1) * ∑ i ∈ Finset.range m, F i v ∂μ := by
      apply integral_mono (hint _) ((integrable_finsetSum _ hF).const_mul _)
      intro v
      change |U (v * w) - U v| ^ d ≤ (m : ℝ) ^ (d - 1) * ∑ i ∈ Finset.range m, F i v
      simpa only [F, D, δ, mul_assoc, mul_inv_cancel_left, h0, hm, mul_one] using
        difference_chain_pow hd (fun i => U (v * c i)) m
    _ ≤ (m : ℝ) ^ (d - 1) * ∑ _i ∈ Finset.range m, A := by
      rw [integral_const_mul, integral_finsetSum _ hF]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hbound) (by positivity)
    _ = A * (m : ℝ) ^ d := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
        ← pow_succ, Nat.sub_add_cancel hd, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hsize d) hA

/-- Lemma 8.1 in integral form, starting from a local difference-of-means
estimate. Fubini counts the set of centers that see each unit of energy.
The forward metric bound puts those centers in a fixed-radius ball of
volume at most `V`. The local Poincaré comparison and integrability are
explicit hypotheses. -/
theorem translation_bound_of_local {W : Type*} [MetricSpace W]
    [MeasurableSpace W] [OpensMeasurableSpace W] [MeasurableMul G]
    (P : W ≃ₜ G) (μ : Measure G) [μ.IsMulRightInvariant] [SFinite μ]
    (ν : Measure W) [SFinite ν] (U : G → ℝ) (e : W → ℝ)
    (hd : 1 ≤ d) {A V b R : ℝ} (hA : 0 ≤ A) (hV : 0 ≤ V)
    (he : ∀ x, 0 ≤ e x) (hi : Integrable e ν)
    (hprod : Integrable (fun z : G × W => (ball (P.symm z.1) b).indicator e z.2) (μ.prod ν))
    (hint : ∀ u, Integrable (fun v => |U (v * u) - U v| ^ d) μ)
    (hlocal : ∀ u, dist 1 u ≤ 1 → ∀ v, |U (v * u) - U v| ^ d ≤
      A * ∫ x in ball (P.symm v) b, e x ∂ν)
    (hcoarse : ∀ x y, dist x y < b → dist (P x) (P y) < R)
    (hball : ∀ v, μ (ball v R) ≠ ∞ ∧ μ.real (ball v R) ≤ V)
    (w : G) {m : ℕ} (c : ℕ → G) (h0 : c 0 = 1) (hm : c m = w)
    (hstep : ∀ i < m, dist (c i) (c (i + 1)) ≤ 1)
    (hsize : (m : ℝ) ≤ 1 + dist 1 w) :
    (∫ v, |U (v * w) - U v| ^ d ∂μ) ≤ A * V * (1 + dist 1 w) ^ d * ∫ x, e x ∂ν := by
  let H (v : G) (x : W) := (ball (P.symm v) b).indicator e x
  have hH : Integrable (Function.uncurry H) (μ.prod ν) := hprod
  have hcount (x : W) : (∫ v, H v x ∂μ) ≤ V * e x := by
    let S := ball (P x) R
    have hS : MeasurableSet S := measurableSet_ball
    have hc : Integrable (S.indicator (fun _ => e x)) μ :=
      (integrable_indicator_iff hS).mpr (integrableOn_const (hball _).1)
    calc
      _ ≤ ∫ v, S.indicator (fun _ => e x) v ∂μ := by
        apply integral_mono_of_nonneg (.of_forall fun _ => Set.indicator_nonneg
          (fun _ _ => he _) _) hc
        apply Eventually.of_forall
        intro v
        change H v x ≤ S.indicator (fun _ => e x) v
        by_cases hx : x ∈ ball (P.symm v) b
        · have hv : v ∈ S := by
            have h := hcoarse x (P.symm v) (mem_ball.mp hx)
            rwa [P.apply_symm_apply, dist_comm, ← mem_ball] at h
          simp only [H, indicator_of_mem hx, indicator_of_mem hv, le_refl]
        · rw [show H v x = 0 from indicator_of_notMem hx _]
          exact Set.indicator_nonneg (fun _ _ => he x) _
      _ ≤ _ := by
        rw [integral_indicator hS, setIntegral_const, smul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hball _).2 (he x)
  have htotal : (∫ v, ∫ x, H v x ∂ν ∂μ) ≤ V * ∫ x, e x ∂ν := by
    rw [integral_integral_swap hH, ← integral_const_mul]
    exact integral_mono hH.integral_prod_right (hi.const_mul V) hcount
  have hunit (u : G) (hu : dist 1 u ≤ 1) :
      (∫ v, |U (v * u) - U v| ^ d ∂μ) ≤ A * (V * ∫ x, e x ∂ν) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left htotal hA)
    rw [← integral_const_mul]
    apply integral_mono (hint u) (hH.integral_prod_left.const_mul A)
    intro v
    change _ ≤ A * ∫ x, H v x ∂ν
    unfold H
    rw [integral_indicator measurableSet_ball]
    exact hlocal _ hu v
  exact (translation_bound_of_unit μ U hd (mul_nonneg hA
    (mul_nonneg hV (integral_nonneg he))) hint hunit w c h0 hm hstep hsize).trans_eq (by ring)

end OneSided
