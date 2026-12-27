module

public import OneSided.RateSplit
public import OneSided.EnvelopeNorm
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# From a finite two-sided splitting to a pair of rate bounds

The spectral gap is chosen after comparing the growth of the whole
operator with the largest of the vector growth rates. This comparison
uses uniform boundedness on a single regular fiber. We then aggregate
all lower bands and remove the exceptional set measurably.
-/

@[expose] public section

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology

namespace OneSided

variable {M X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

namespace MeasurableSplitting

/-- Multiplying a vector sequence by a geometric weight whose logarithm
is below the negative growth rate yields a null sequence. -/
theorem decay {T : ℕ → X →L[ℝ] X} {v : X} {a b : ℝ}
    (h : v ≠ 0 → Tendsto (fun n : ℕ => log ‖T n v‖ / n) atTop (𝓝 a))
    (hab : a < -b) :
    Tendsto (fun n : ℕ => exp b ^ n * ‖T n v‖) atTop (𝓝 0) := by
  by_cases hv : v = 0
  · simp [hv]
  obtain ⟨c,hac,hcb⟩ := exists_between hab
  have he : exp (b + c) < 1 := exp_lt_one_iff.mpr (by linarith only [hcb])
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (exp_nonneg _) he)
    (.of_forall fun _ => mul_nonneg (pow_nonneg (exp_nonneg _) _) (norm_nonneg _)) ?_
  filter_upwards [(h hv).eventually (gt_mem_nhds hac), eventually_gt_atTop 0] with n hn hn0
  rw [exp_add, mul_pow]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (exp_nonneg _) _)
  by_cases ht : T n v = 0
  · simpa [ht] using (pow_nonneg (exp_nonneg c) n)
  have hlog := (div_lt_iff₀ (Nat.cast_pos.mpr hn0 : (0 : ℝ) < n)).mp hn
  rw [mul_comm, ← log_exp c, ← log_pow] at hlog
  exact ((log_lt_log_iff (norm_pos_iff.mpr ht) (pow_pos (exp_pos c) n)).mp hlog).le

/-- Finite sums of vectors from slower bands satisfy the same bound. -/
theorem decay_sum {ι : Type} [Fintype ι] {T : ℕ → X →L[ℝ] X}
    {v : ι → X} {b : ℝ} {a : ι → ℝ}
    (h : ∀ i, v i ≠ 0 → Tendsto (fun n : ℕ => log ‖T n (v i)‖ / n) atTop (𝓝 (a i)))
    (hab : ∀ i, a i < -b) :
    Tendsto (fun n : ℕ => exp b ^ n * ‖T n (∑ i, v i)‖) atTop (𝓝 0) := by
  have hu := tendsto_finsetSum (f := fun i n => exp b ^ n * ‖T n (v i)‖)
    (a := fun _ => 0) Finset.univ (fun i _ => decay (h i) (hab i))
  simp only [Finset.sum_const_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun _ => mul_nonneg (pow_nonneg (exp_nonneg _) _) (norm_nonneg _)) ?_
  intro n
  dsimp only
  rw [map_sum, ← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pow_nonneg (exp_nonneg _) _)

/-- If a normalized sequence converges pointwise to zero, its operator
growth exponent cannot exceed the normalizing exponent. Positivity of
the operator rate rules out any difficulty with the convention log 0 = 0. -/
theorem operator_rate_le [CompleteSpace X] {T : ℕ → X →L[ℝ] X} {a b : ℝ}
    (ha : 0 < a) (htop : Tendsto (fun n : ℕ => log ‖T n‖ / n) atTop (𝓝 a))
    (h : ∀ z, Tendsto (fun n : ℕ => exp (-b) ^ n * ‖T n z‖) atTop (𝓝 0)) :
    a ≤ b := by
  by_contra! hlt
  obtain ⟨c,hbc,hca⟩ := exists_between (max_lt hlt ha)
  have h0 : 0 < c := (le_max_right _ _).trans_lt hbc
  have hpos : 0 < -b + c := by linarith only [(le_max_left _ _).trans_lt hbc]
  let U (n : ℕ) := exp (-b) ^ n • T n
  have hbound (z : X) : ∃ C, ∀ n, ‖U n z‖ ≤ C := by
    have ht : Tendsto (fun n => ‖U n z‖) atTop (𝓝 0) := by
      simpa only [U, smul_apply, norm_smul,
        Real.norm_of_nonneg (pow_nonneg (exp_nonneg _) _)] using h z
    obtain ⟨C,hC⟩ := ht.bddAbove_range
    exact ⟨C,fun n => hC (mem_range_self n)⟩
  obtain ⟨C,hC⟩ := banach_steinhaus (g := U) hbound
  obtain ⟨n,hn,hn0,hnC⟩ := ((htop.eventually (lt_mem_nhds hca)).and
    ((eventually_gt_atTop 0).and ((tendsto_pow_atTop_atTop_of_one_lt
      (one_lt_exp_iff.mpr hpos)).eventually (eventually_gt_atTop C)))).exists
  have hlog := (lt_div_iff₀ (Nat.cast_pos.mpr hn0 : (0 : ℝ) < n)).mp hn
  have hnz : 0 < ‖T n‖ := by
    by_contra! hz
    rw [le_antisymm hz (norm_nonneg _), log_zero] at hlog
    exact (mul_nonneg h0.le (Nat.cast_nonneg _)).not_gt hlog
  rw [mul_comm, ← log_exp c, ← log_pow] at hlog
  have hpow := (log_lt_log_iff (pow_pos (exp_pos c) n) hnz).mp hlog
  have hub := hC n
  rw [exp_add, mul_pow] at hnC
  simp only [U, norm_smul, Real.norm_of_nonneg (pow_nonneg (exp_nonneg _) _)] at hub
  exact hnC.not_ge ((mul_le_mul_of_nonneg_left hpow.le
    (pow_nonneg (exp_nonneg _) _)).trans hub)

end MeasurableSplitting

variable [MetricSpace M] [MeasurableSpace M]
  {g : M ≃ₜ M}

/-- Finite direct-sum data in terms of projections. We only need
annihilation on the fastest band. The index type allows a single band,
in which case the slow projection will be zero. -/
structure MeasurableSplitting (D : LinearData g X) (μ : Measure M) where
  k : ℕ
  rate : Fin (k + 1) → ℝ
  decreasing : StrictAnti rate
  P : Fin (k + 1) → M → X →L[ℝ] X
  meas : ∀ i, Measurable (P i)
  regular : ∀ᵐ x ∂μ, (∀ z, (∑ i, P i x z) = z) ∧ (∃ z, P 0 x z ≠ 0) ∧
    (∀ i : Fin k, ∀ z, P i.succ x (P 0 x z) = 0) ∧
    ∀ i z, P i (g x) (D.F x z) = D.F x (P i x z)
  growth : ∀ᵐ x ∂μ, ∀ i z, P i x z ≠ 0 →
    Tendsto (fun n : ℕ => log ‖travel g D.F n x (P i x z)‖ / n) atTop (𝓝 (rate i)) ∧
    Tendsto (fun n : ℕ => log ‖D.backward n x (P i x z)‖ / n) atTop (𝓝 (-rate i))

namespace MeasurableSplitting

variable {D : LinearData g X} {μ : Measure M} (S : MeasurableSplitting D μ)

/-- It suffices to compare the operator rate and the band rates at one
point where both sets of limits exist. -/
theorem top_le [FiniteDimensional ℝ X] [IsProbabilityMeasure μ]
    {a : ℝ} (ha : 0 < a)
    (htop : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => log ‖travel g D.F n x‖ / n) atTop (𝓝 a)) :
    a ≤ S.rate 0 := by
  obtain ⟨x,hx,hreg,hgr⟩ := (htop.and (S.regular.and S.growth)).exists
  by_contra! hlt
  obtain ⟨b,hb,hba⟩ := exists_between hlt
  refine hba.not_ge (operator_rate_le (T := fun n => travel g D.F n x) ha hx ?_)
  intro z
  have hd := decay_sum (T := fun n => travel g D.F n x) (a := S.rate)
    (v := fun i => S.P i x z) (b := -b) (fun i hi => (hgr i z hi).1)
    (fun i => by rw [neg_neg]; exact (S.decreasing.antitone (Fin.zero_le i)).trans_lt hb)
  rw [hreg.1 z] at hd
  exact hd

/-- Choose the two logarithmic thresholds strictly inside the gap,
also when there is no second band. -/
theorem thresholds (h : 0 < S.rate 0) :
    ∃ u v : ℝ, 0 < u ∧ u < v ∧ v < S.rate 0 ∧ ∀ i : Fin S.k, S.rate i.succ < u := by
  let U := insert (0 : ℝ) (Finset.univ.image fun i : Fin S.k => S.rate i.succ)
  have h0 : (0 : ℝ) ∈ U := Finset.mem_insert_self ..
  have hu : U.max' ⟨0,h0⟩ < S.rate 0 := by
    apply (Finset.max'_lt_iff _ _).mpr
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact h
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx'
    exact S.decreasing i.succ_pos
  obtain ⟨u,hu₁,hu₂⟩ := exists_between hu
  obtain ⟨v,hv₁,hv₂⟩ := exists_between hu₂
  refine ⟨u,v,(U.le_max' _ h0).trans_lt hu₁,hv₁,hv₂,fun i => ?_⟩
  have hi : S.rate i.succ ∈ U :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  exact (U.le_max' _ hi).trans_lt hu₁

/-- Use the fastest projection and its complement. Truncating both
on a measurable null set makes the convergence statements pointwise.
Only equivariance uses preservation of null sets. -/
theorem of_positive (hg : MeasurePreserving g μ μ) (h : 0 < S.rate 0) :
    Nonempty (RateSplit D μ) := by
  obtain ⟨u,v,hu,huv,hv,hslow⟩ := S.thresholds h
  let Q := fun x => ContinuousLinearMap.id ℝ X - S.P 0 x
  have hQ : Measurable Q := by
    have hc : Continuous (fun L : X →L[ℝ] X => ContinuousLinearMap.id ℝ X - L) :=
      continuous_const.sub continuous_id
    exact hc.measurable.comp (S.meas 0)
  have htail : ∀ᵐ x ∂μ, ∀ z, Q x z = ∑ i : Fin S.k, S.P i.succ x z := by
    filter_upwards [S.regular] with x hx z
    have heq := hx.1 z
    rw [Fin.sum_univ_succ] at heq
    exact sub_eq_iff_eq_add'.mpr heq.symm
  have hdecay : ∀ᵐ x ∂μ, ∀ z,
      Tendsto (fun n : ℕ => exp v ^ n * ‖D.backward n x (S.P 0 x z)‖) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ => (exp u)⁻¹ ^ n * ‖travel g D.F n x (Q x z)‖) atTop (𝓝 0) := by
    filter_upwards [S.growth,htail] with x hx hq z
    refine ⟨decay (T := fun n => D.backward n x) (a := -S.rate 0) (b := v)
      (v := S.P 0 x z) (fun hz => (hx 0 z hz).2)
      (neg_lt_neg hv), ?_⟩
    have hf (i : Fin S.k) (hi : S.P i.succ x z ≠ 0) := (hx i.succ z hi).1
    have hd := decay_sum (ι := Fin S.k) (T := fun n => travel g D.F n x)
      (a := fun i : Fin S.k => S.rate i.succ) (v := fun i : Fin S.k => S.P i.succ x z)
      (b := -u) hf
      (fun i => by rw [neg_neg]; exact hslow i)
    rw [hq z]
    rw [exp_neg] at hd
    exact hd
  obtain ⟨N,hbad,hN,hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hdecay)
  have hfull : ∀ᵐ x ∂μ, x ∈ Nᶜ := compl_mem_ae_iff.mpr hnull
  refine ⟨⟨Nᶜ.indicator (S.P 0),Nᶜ.indicator Q,
    (S.meas 0).indicator hN.compl,hQ.indicator hN.compl,exp v,exp u,
    one_lt_exp_iff.mpr (hu.trans huv),exp_pos _,exp_lt_exp.mpr huv,?_,?_,?_⟩⟩
  · filter_upwards [hfull,hg.quasiMeasurePreserving.ae hfull,S.regular,htail] with x hx hgx hr ht
    simp only [indicator_of_mem hx, indicator_of_mem hgx]
    refine ⟨fun z => by simp [Q], ?_, hr.2.2.2 0, ?_⟩
    · obtain ⟨z,hz⟩ := hr.2.1
      refine ⟨S.P 0 x z,hz,?_⟩
      rw [ht]
      exact Finset.sum_eq_zero fun i _ => hr.2.2.1 i z
    · intro z
      simp only [Q,sub_apply,ContinuousLinearMap.id_apply,
        map_sub,hr.2.2.2]
  · intro x z
    by_cases hx : x ∈ Nᶜ
    · rw [indicator_of_mem hx]
      exact ((by_contradiction (fun hn => hx (hbad hn))) z).1
    · simp [indicator_of_notMem hx]
  · intro x z
    by_cases hx : x ∈ Nᶜ
    · rw [indicator_of_mem hx]
      exact ((by_contradiction (fun hn => hx (hbad hn))) z).2
    · simp [indicator_of_notMem hx]

include S in
/-- Passage from finitely many Lyapunov bands to a two-rate splitting
when the forward operator exponent is positive. -/
theorem toRateSplit [FiniteDimensional ℝ X] [IsProbabilityMeasure μ]
    (hg : MeasurePreserving g μ μ) {a : ℝ} (ha : 0 < a)
    (htop : ∀ᵐ x ∂μ, Tendsto (fun n : ℕ => log ‖travel g D.F n x‖ / n) atTop (𝓝 a)) :
    Nonempty (RateSplit D μ) :=
  S.of_positive hg (ha.trans_le (S.top_le ha htop))

end MeasurableSplitting
end OneSided
