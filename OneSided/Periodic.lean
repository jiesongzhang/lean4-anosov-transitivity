module

public import OneSided.Growth
public import Mathlib.Dynamics.Ergodic.EmpiricalMeasure
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# From periodic rates to uniform subexponential distortion

For a continuous subadditive logarithmic distortion, a sequence of long
segments with positive average yields an invariant measure by compactness.
A finite block estimate and dominated convergence exclude such a measure
if the periodic rates coincide. The spectral inputs are specified in
`PeriodicData`. In particular we do not assume transitivity or that the
periodic points are dense.
-/

@[expose] public section

namespace OneSided

open Function MeasureTheory Filter Set Real
open scoped Topology BoundedContinuousFunction

variable {M : Type} [MetricSpace M] {g : M → M} {D : ℕ → ℝ}

/-- Logarithmic rate along a full sequence of times. -/
def HasGap (u : ℕ → M → ℝ) (x : M) (a : ℝ) : Prop :=
  Tendsto (fun n : ℕ => u n x / (n : ℝ)) atTop (𝓝 a)

/-- Logarithmic rate along multiples of a return time. -/
def HasReturnGap (u : ℕ → M → ℝ) (p : M) (k : ℕ) (a : ℝ) : Prop :=
  Tendsto (fun n : ℕ => u (k * n) p / ((k * n : ℕ) : ℝ)) atTop (𝓝 a)

/-- Any strictly positive gap on an ergodic component is detected by
some positive periodic gap. No approximation of its size is used. -/
def DetectsPositiveGaps (g : M → M) (u : ℕ → M → ℝ) : Prop :=
  letI := borel M
  ∀ ν : ProbabilityMeasure M, Ergodic g ν → ∀ a : ℝ, 0 < a →
    (∀ᵐ y ∂(ν : Measure M), HasGap u y a) →
    ∃ (p : M) (k : ℕ) (b : ℝ), 0 < k ∧ IsPeriodicPt g k p ∧ HasReturnGap u p k b ∧ 0 < b

/-- The cocycle u is log distortion, D is its exponentiated running
maximum, and the two periodic rates are per unit time. The envelope
condition only requires an upper comparison. The last three fields
record the spectral inputs from the return-matrix formula, ergodic
identification of component rates, and detection of positive gaps by
periodic returns. -/
structure PeriodicData (g : M → M) (D : ℕ → ℝ) where
  u : ℕ → M → ℝ
  lo : M → ℕ → ℝ
  hi : M → ℕ → ℝ
  continuous : Continuous g
  regular : ∀ n, Continuous (u n)
  zero : ∀ x, u 0 x = 0
  nonneg : ∀ n x, 0 ≤ u n x
  subadd : ∀ m n x, u (m + n) x ≤ u m x + u n (g^[m] x)
  envelope : ∀ j, ∃ i ≤ j, ∃ x, log (D j) ≤ u i x
  return_gap : ∀ p k, 0 < k → IsPeriodicPt g k p → HasReturnGap u p k (hi p k - lo p k)
  components :
    letI := borel M
    ∀ μ : ProbabilityMeasure M, MeasurePreserving g μ μ →
      ∀ᵐ x ∂(μ : Measure M), ∃ (ν : ProbabilityMeasure M) (a : ℝ),
        Ergodic g ν ∧ HasGap u x a ∧ ∀ᵐ y ∂(ν : Measure M), HasGap u y a
  detection : DetectsPositiveGaps g u

namespace PeriodicData

variable (h : PeriodicData g D)

/-- Only rates on the *same* periodic orbit are compared. -/
def oneRate : Prop :=
  ∀ p : M, ∀ k : ℕ, 0 < k → IsPeriodicPt g k p → h.lo p k = h.hi p k

/-- Uniform linear majorant obtained from the one-step bound. -/
theorem linear [CompactSpace M] : ∃ C : ℝ, 0 ≤ C ∧
    ∀ n : ℕ, ∀ x, h.u n x ≤ (n : ℝ) * C := by
  obtain ⟨C, hC⟩ := (isCompact_range (h.regular 1)).bddAbove
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro n x
  induction n with
  | zero => simp [h.zero]
  | succ n ih =>
    have hb := (hC (mem_range_self (g^[n] x))).trans (le_max_left _ 0)
    apply (h.subadd n 1 x).trans
    rw [Nat.cast_succ, add_mul, one_mul]
    exact add_le_add ih hb

/-- Sum the subadditive inequalities for all offsets simultaneously.
The auxiliary sequence v records the distortion remaining after i steps. -/
theorem block_bound {C : ℝ} (hC : 0 ≤ C) (hlin : ∀ n : ℕ, ∀ x, h.u n x ≤ (n : ℝ) * C)
    (x : M) (n l : ℕ) (hl : l ≤ n) :
    (l : ℝ) * h.u n x ≤ birkhoffSum g (h.u l) n x + 2 * (l : ℝ) ^ 2 * C := by
  let N := n - l
  let v (i : ℕ) := h.u (n - i) (g^[i] x)
  have hhead : (l : ℝ) * (h.u n x - l * C) ≤ ∑ i ∈ Finset.range l, v i := by
    have hbound (i : ℕ) (hi : i ∈ Finset.range l) : h.u n x - l * C ≤ v i := by
      have hil := (Finset.mem_range.mp hi).le
      have hh := h.subadd i (n - i) x
      rw [Nat.add_sub_of_le (hil.trans hl)] at hh
      have hi' := (hlin i x).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hil) hC)
      unfold v
      linarith only [hh, hi']
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
      (Finset.sum_le_sum hbound)
  have htail : ∑ i ∈ Finset.range l, v (N + i) ≤ (l : ℝ) * (l * C) := by
    have hbound (i : ℕ) (_ : i ∈ Finset.range l) : v (N + i) ≤ l * C := by
      have hi : n - (N + i) ≤ l := by unfold N; omega
      exact (hlin _ _).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hC)
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
      (Finset.sum_le_sum hbound)
  have hmiddle (i : ℕ) (hi : i ∈ Finset.range N) :
      v i ≤ h.u l (g^[i] x) + v (l + i) := by
    have hi' := Finset.mem_range.mp hi
    unfold N at hi'
    have hstep := h.subadd l (n - (l + i)) (g^[i] x)
    rw [show l + (n - (l + i)) = n - i by omega, ← iterate_add_apply] at hstep
    exact hstep
  have hsum := Finset.sum_le_sum hmiddle
  rw [Finset.sum_add_distrib] at hsum
  have htel := Finset.sum_range_add v l N
  rw [Nat.add_comm l N, Finset.sum_range_add] at htel
  have hnonneg : ∑ i ∈ Finset.range N, h.u l (g^[i] x) ≤ birkhoffSum g (h.u l) n x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le n l))
      fun i _ _ => h.nonneg _ _
  linarith only [hhead, htail, hsum, htel, hnonneg]

/-- Allow both the starting point and the number of iterates to vary.
The two endpoint contributions are uniformly negligible. -/
theorem invariant_cluster [MeasurableSpace M] [BorelSpace M]
    (hg : Continuous g) (x : ℕ → M) (n : ℕ → ℕ) (hn : Tendsto n atTop atTop)
    (μ : ProbabilityMeasure M)
    (hμ : MapClusterPt μ atTop
      (fun i => (empiricalMeasure g (x i) (n i)).toProbabilityMeasure)) :
    MeasurePreserving g μ μ := by
  refine ⟨hg.measurable, ext_of_forall_integral_eq_of_IsFiniteMeasure ?_⟩
  intro φ
  rw [integral_map hg.aemeasurable φ.continuous.aestronglyMeasurable]
  refine ProbabilityMeasure.integral_comp_eq_integral_of_mapClusterPt hg hμ (g := φ) ?_
  obtain ⟨B, hB⟩ := Metric.isBounded_range_iff.1 φ.isBounded_range
  have hlen : Tendsto (fun i => ((n i + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp hn)
  have herr : Tendsto (fun i => B / ((n i + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlen
  apply squeeze_zero_norm _ herr
  intro i
  simp only [Measure.coe_toProbabilityMeasure, integral_empiricalMeasure_eq_birkhoffaverage,
    birkhoffAverage_comp_apply, birkhoffAverage_apply_congr_ring (R := NNReal) (S := ℝ)]
  rw [← dist_eq_norm, dist_birkhoffAverage_apply_birkhoffAverage]
  exact div_le_div_of_nonneg_right (hB _ _) (Nat.cast_nonneg _)

/-- All invariant probabilities have zero limiting average distortion.
This step uses the spectral inputs, not density of periodic points. -/
theorem integral_limit [CompactSpace M] (hp : h.oneRate) :
    letI := borel M
    ∀ μ : ProbabilityMeasure M, MeasurePreserving g μ μ →
      Tendsto (fun n : ℕ => (∫ y, h.u n y ∂(μ : Measure M)) / (n : ℝ)) atTop (𝓝 0) := by
  let := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro μ hμ
  obtain ⟨C, hC, hbound⟩ := h.linear
  have he : ∀ᵐ x ∂(μ : Measure M), HasGap h.u x 0 := by
    filter_upwards [h.components μ hμ] with x hx
    obtain ⟨ν, a, hν, hx, hy⟩ := hx
    have heq : a = 0 := by
      have hn : 0 ≤ a := ge_of_tendsto hx (.of_forall fun n =>
        div_nonneg (h.nonneg n x) (Nat.cast_nonneg n))
      refine le_antisymm (le_of_not_gt ?_) hn
      intro ha
      obtain ⟨p,k,b,hk,hpk,hb,hpos⟩ := h.detection ν hν a ha hy
      have heq := tendsto_nhds_unique hb (h.return_gap p k hk hpk)
      rw [hp p k hk hpk, sub_self] at heq
      exact hpos.ne' heq
    rwa [← heq]
  let F (n : ℕ) (x : M) := h.u n x / (n : ℝ)
  have hmeas (n : ℕ) : AEStronglyMeasurable (F n) (μ : Measure M) :=
    ((h.regular n).div_const (n : ℝ)).aestronglyMeasurable
  have hdom (n : ℕ) : ∀ᵐ x ∂(μ : Measure M), ‖F n x‖ ≤ C := by
    refine .of_forall fun x => ?_
    unfold F
    rw [Real.norm_of_nonneg (div_nonneg (h.nonneg _ _) (Nat.cast_nonneg _))]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using hC
    · rw [div_le_iff₀ (Nat.cast_pos.mpr hn), mul_comm C]
      exact hbound _ _
  have hconv := tendsto_integral_of_dominated_convergence (f := fun _ => (0 : ℝ))
    (fun _ => C) hmeas (integrable_const C) hdom he
  simpa only [F, integral_div, integral_zero] using hconv

/-- A positive growth witness for every long segment in a sequence
forces a positive lower bound on every normalized block integral of an
invariant probability. -/
theorem large_blocks [CompactSpace M] {δ : ℝ} (x : ℕ → M) (n : ℕ → ℕ)
    (hn : Tendsto n atTop atTop)
    (hbig : ∀ i, δ * ((n i + 1 : ℕ) : ℝ) ≤ h.u (n i + 1) (x i)) :
    letI := borel M
    ∃ μ : ProbabilityMeasure M, MeasurePreserving g μ μ ∧
      ∀ l : ℕ, δ * (l : ℝ) ≤ ∫ y, h.u l y ∂(μ : Measure M) := by
  let := borel M
  let : BorelSpace M := ⟨rfl⟩
  let ν (i : ℕ) := (empiricalMeasure g (x i) (n i)).toProbabilityMeasure
  obtain ⟨μ, _, hμ⟩ := isCompact_univ.exists_mapClusterPt (u := ν) (f := atTop) (by simp)
  refine ⟨μ, invariant_cluster h.continuous x n hn μ hμ, ?_⟩
  obtain ⟨U, hUl, hU⟩ := mapClusterPt_iff_ultrafilter.mp hμ
  obtain ⟨C, hC, hlin⟩ := h.linear
  intro l
  have hu := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hU
    (BoundedContinuousFunction.mkOfCompact ⟨h.u l, h.regular l⟩)
  have hlen : Tendsto (fun i => ((n i + 1 : ℕ) : ℝ)) (U : Filter ℕ) atTop :=
    tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp (hn.mono_left hUl))
  have herr : Tendsto (fun i => (2 * (l : ℝ) ^ 2 * C) / ((n i + 1 : ℕ) : ℝ))
      (U : Filter ℕ) (𝓝 0) := tendsto_const_nhds.div_atTop hlen
  have htotal := hu.add herr
  rw [add_zero] at htotal
  apply ge_of_tendsto htotal
  filter_upwards [(hn.mono_left hUl).eventually_ge_atTop l] with i hi
  change δ * (l : ℝ) ≤ (∫ y, h.u l y ∂empiricalMeasure g (x i) (n i)) + _
  rw [integral_empiricalMeasure_eq_birkhoffaverage, birkhoffAverage_apply_congr_ring NNReal ℝ,
    birkhoffAverage, smul_eq_mul, ← div_eq_inv_mul, ← add_div, le_div_iff₀ (by positivity)]
  have hb := h.block_bound hC hlin (x i) (n i + 1) l (le_trans hi (Nat.le_succ _))
  linarith only [hb, mul_le_mul_of_nonneg_left (hbig i) (Nat.cast_nonneg l)]

/-- Equal extremal rates at each return imply uniform subexponential
growth of the running distortion envelope. -/
theorem subexp [CompactSpace M] (hp : h.oneRate) : Subexp D := by
  intro δ hδ
  by_contra! hbad
  obtain ⟨C, hC, hlin⟩ := h.linear
  have hseq (i : ℕ) : ∃ n : ℕ, ∃ x : M, i ≤ n ∧
      δ * ((n + 1 : ℕ) : ℝ) ≤ h.u (n + 1) x := by
    obtain ⟨j, hj⟩ := hbad ((i : ℝ) * C)
    obtain ⟨k, hkj, x, hx⟩ := h.envelope j
    have hik : i < k := by
      by_contra! hki
      have hu := (hlin k x).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hki) hC)
      linarith only [hj, hx, hu, mul_nonneg hδ.le (Nat.cast_nonneg j)]
    cases k with
    | zero => omega
    | succ n =>
      refine ⟨n, x, by omega, ?_⟩
      have hδk := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hkj) hδ.le
      linarith only [hδk, hj, hx, mul_nonneg (Nat.cast_nonneg i) hC]
  choose n x hn hbig using hseq
  have hnt : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  obtain ⟨μ, hμ, hlow⟩ := h.large_blocks x n hnt hbig
  have hlim := h.integral_limit hp μ hμ
  apply hδ.not_ge
  apply ge_of_tendsto hlim
  filter_upwards [eventually_gt_atTop 0] with l hl
  exact (le_div_iff₀ (Nat.cast_pos.mpr hl)).mpr (hlow l)

/-- For a genuine envelope, subexponential growth also forces all
periodic gaps to vanish. This direction uses only the return formula. -/
theorem oneRate_of_subexp (hE : ∀ n x, h.u n x ≤ log (D n)) (hs : Subexp D) :
    h.oneRate := by
  intro p k hk hp
  have hlim := h.return_gap p k hk hp
  unfold HasReturnGap at hlim
  have hpos : 0 ≤ h.hi p k - h.lo p k :=
    ge_of_tendsto hlim (.of_forall fun n =>
      div_nonneg (h.nonneg _ _) (Nat.cast_nonneg _))
  have hneg : h.hi p k - h.lo p k ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨A, hA⟩ := hs ε hε
    have hkn : Tendsto (fun n => k * n) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hk) tendsto_id
    have herr : Tendsto (fun n => A / ((k * n : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hkn)
    apply le_of_tendsto_of_tendsto hlim (herr.add_const ε)
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hkn' : 0 < ((k * n : ℕ) : ℝ) := by positivity
    have he := div_le_div_of_nonneg_right ((hE (k * n) p).trans (hA _)) hkn'.le
    rwa [add_div, mul_div_cancel_right₀ _ hkn'.ne'] at he
  exact (sub_eq_zero.mp (le_antisymm hneg hpos)).symm

theorem oneRate_iff [CompactSpace M] (hE : ∀ n x, h.u n x ≤ log (D n)) :
    h.oneRate ↔ Subexp D :=
  ⟨h.subexp, h.oneRate_of_subexp hE⟩

end PeriodicData

/-- The original envelope sampled at multiples of N controls all
segments for the iterated system. -/
theorem Subexp.iterate (hs : Subexp D) (N : ℕ) : Subexp (fun j => D (N * j)) := by
  intro δ hδ
  obtain ⟨A, hA⟩ := hs (δ / ((N : ℝ) + 1)) (by positivity)
  refine ⟨A, fun j => (hA (N * j)).trans ?_⟩
  rw [Nat.cast_mul, ← mul_assoc]
  have hdiv : δ / ((N : ℝ) + 1) * N ≤ δ := by
    apply (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (by positivity : 0 ≤ δ / ((N : ℝ) + 1))).trans
    rw [div_mul_cancel₀ _ (by positivity)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg _))

end OneSided
