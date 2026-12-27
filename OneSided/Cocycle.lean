module

public import OneSided.Periodic
public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Distortion of a linear cocycle

Represent the stable derivative in a normed model fiber. A different
isometric frame may be chosen at each base point. Only the scalar
distortion functions must be continuous. The finite products, their
condition numbers and the all-segment envelope are constructed here.
-/

@[expose] public section

namespace OneSided

open Function MeasureTheory Filter Set Real

variable {M E : Type} [MetricSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : M → M}

/-- Quasiconformal distortion measured in the given norm. -/
noncomputable def distortion (A : E ≃L[ℝ] E) : ℝ :=
  ‖A.toContinuousLinearMap‖ * ‖A.symm.toContinuousLinearMap‖

theorem distortion_ge_one [Nontrivial E] (A : E ≃L[ℝ] E) : 1 ≤ distortion A := by
  have h : A.toContinuousLinearMap.comp A.symm.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ E := by
    apply ContinuousLinearMap.ext
    intro v
    exact A.apply_symm_apply v
  exact (ContinuousLinearMap.norm_id (𝕜 := ℝ) (E := E)).symm.le.trans
    (h ▸ A.toContinuousLinearMap.opNorm_comp_le A.symm.toContinuousLinearMap)

theorem distortion_trans (A B : E ≃L[ℝ] E) :
    distortion (A.trans B) ≤ distortion A * distortion B := by
  have hf := B.toContinuousLinearMap.opNorm_comp_le A.toContinuousLinearMap
  have hr := A.symm.toContinuousLinearMap.opNorm_comp_le B.symm.toContinuousLinearMap
  unfold distortion
  apply (mul_le_mul hf hr (norm_nonneg _) (by positivity)).trans
  exact le_of_eq (by ring)

/-- Composition in forward orbit order, including the empty segment. -/
def segment (g : M → M) (F : M → E ≃L[ℝ] E) : ℕ → M → E ≃L[ℝ] E
  | 0, _ => ContinuousLinearEquiv.refl ℝ E
  | n + 1, x => (segment g F n x).trans (F (g^[n] x))

omit [MetricSpace M] in
theorem segment_add (F : M → E ≃L[ℝ] E) (m n : ℕ) (x : M) :
    segment g F (m + n) x = (segment g F m x).trans (segment g F n (g^[m] x)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc]
    simp only [segment, ih,
      show g^[m + n] x = g^[n] (g^[m] x) by rw [Nat.add_comm, iterate_add_apply]]
    rfl

omit [MetricSpace M] in
/-- Products along a periodic orbit are actual powers of the return
map, including the inverse products in the distortion. -/
theorem segment_return (F : M → E ≃L[ℝ] E) {p : M} {k : ℕ}
    (hp : IsPeriodicPt g k p) (n : ℕ) :
    (segment g F (k * n) p).toContinuousLinearMap =
      (segment g F k p).toContinuousLinearMap ^ n ∧
    (segment g F (k * n) p).symm.toContinuousLinearMap =
      (segment g F k p).symm.toContinuousLinearMap ^ n := by
  induction n with
  | zero => simp only [Nat.mul_zero, pow_zero]; exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [Nat.mul_succ, segment_add, show g^[k * n] p = p from hp.mul_const n]
    constructor
    · rw [pow_succ', ← ih.1]
      rfl
    · rw [pow_succ, ← ih.2]
      rfl

/-- Scalar continuity permits the use of frames which need not vary continuously. -/
structure Cocycle (g : M → M) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  step : M → E ≃L[ℝ] E
  continuous : Continuous g
  regular : ∀ n : ℕ, Continuous (fun x => distortion (segment g step n x))

namespace Cocycle

variable (C : Cocycle g E)

noncomputable def logDist (n : ℕ) (x : M) : ℝ := log (distortion (segment g C.step n x))

noncomputable def values (n : ℕ) : Set ℝ :=
  range fun z : Fin (n + 1) × M => distortion (segment g C.step z.1.val z.2)

/-- Supremum over all base points and all times through n. -/
noncomputable def envelope (n : ℕ) : ℝ := sSup (C.values n)

variable [Nontrivial E]

theorem subadd (m n : ℕ) (x : M) :
    C.logDist (m + n) x ≤ C.logDist m x + C.logDist n (g^[m] x) := by
  unfold logDist
  rw [segment_add]
  have hp (L : E ≃L[ℝ] E) := zero_lt_one.trans_le (distortion_ge_one L)
  exact (log_le_log (hp _) (distortion_trans _ _)).trans
    (log_mul (hp _).ne' (hp _).ne').le

theorem log_zero (x : M) : C.logDist 0 x = 0 := by
  change log (‖ContinuousLinearMap.id ℝ E‖ * ‖ContinuousLinearMap.id ℝ E‖) = 0
  rw [ContinuousLinearMap.norm_id, one_mul, log_one]

variable [CompactSpace M]

omit [Nontrivial E] in
private theorem compact_values (n : ℕ) : IsCompact (C.values n) :=
  isCompact_range (continuous_prod_of_discrete_left.mpr (fun i => C.regular i.val))

omit [Nontrivial E] in
theorem dist_le_envelope (x : M) {i n : ℕ} (hi : i ≤ n) :
    distortion (segment g C.step i x) ≤ C.envelope n :=
  le_csSup (C.compact_values n).bddAbove ⟨(⟨i, Nat.lt_succ_of_le hi⟩, x), rfl⟩

variable [Nonempty M]

omit [Nontrivial E] in
theorem attained (n : ℕ) :
    ∃ i ≤ n, ∃ x : M, C.envelope n = distortion (segment g C.step i x) := by
  obtain ⟨⟨i,x⟩, hx⟩ := (C.compact_values n).sSup_mem (range_nonempty _)
  exact ⟨i.val, Nat.le_of_lt_succ i.isLt, x, hx.symm⟩

theorem envelope_lower (n : ℕ) : 1 ≤ C.envelope n := by
  obtain ⟨_, _, _, heq⟩ := C.attained n
  rw [heq]
  exact distortion_ge_one _

/-- One-step upper bounds give the exponential ceiling needed to
choose local scales near the boundary of the basin. -/
theorem envelope_upper {H : ℝ} (hH : 1 ≤ H)
    (hF : ∀ x, ‖(C.step x).toContinuousLinearMap‖ ≤ H)
    (hI : ∀ x, ‖(C.step x).symm.toContinuousLinearMap‖ ≤ H) (n : ℕ) :
    C.envelope n ≤ H ^ (2 * n) := by
  have hpH := zero_lt_one.trans_le hH
  have hprod (i : ℕ) (x : M) : distortion (segment g C.step i x) ≤ H ^ (2 * i) := by
    induction i with
    | zero =>
      change ‖ContinuousLinearMap.id ℝ E‖ * ‖ContinuousLinearMap.id ℝ E‖ ≤ _
      simp [ContinuousLinearMap.norm_id]
    | succ i ih =>
      have hstep : distortion (C.step (g^[i] x)) ≤ H ^ 2 := by
        rw [sq]
        exact mul_le_mul (hF _) (hI _) (norm_nonneg _) hpH.le
      rw [segment, Nat.mul_succ, pow_add]
      apply (distortion_trans _ _).trans
      exact mul_le_mul ih hstep (zero_le_one.trans (distortion_ge_one _)) (by positivity)
  obtain ⟨i, hi, x, hx⟩ := C.attained n
  rw [hx]
  exact (hprod i x).trans (pow_le_pow_right₀ hH (Nat.mul_le_mul_left 2 hi))

/-- The return formula concerns the powers of the actual return maps.
The two ergodic-theoretic fields only concern asymptotic rates. -/
structure Spectrum (C : Cocycle g E) where
  lo : M → ℕ → ℝ
  hi : M → ℕ → ℝ
  return_gap : ∀ p k, 0 < k → IsPeriodicPt g k p →
    HasReturnGap C.logDist p k (hi p k - lo p k)
  components :
    letI := borel M
    ∀ μ : ProbabilityMeasure M, MeasurePreserving g μ μ →
      ∀ᵐ x ∂(μ : Measure M), ∃ (ν : ProbabilityMeasure M) (a : ℝ),
        Ergodic g ν ∧ HasGap C.logDist x a ∧ ∀ᵐ y ∂(ν : Measure M), HasGap C.logDist y a
  detection : DetectsPositiveGaps g C.logDist

variable {C}

/-- Feed the true operator-norm cocycle and its supremum into the
subadditive argument. -/
noncomputable def Spectrum.periodic (s : C.Spectrum) : PeriodicData g C.envelope where
  u := C.logDist
  lo := s.lo
  hi := s.hi
  continuous := C.continuous
  regular n := (C.regular n).log (fun _ =>
    (zero_lt_one.trans_le (distortion_ge_one _)).ne')
  zero := C.log_zero
  nonneg _ _ := log_nonneg (distortion_ge_one _)
  subadd := C.subadd
  envelope j := by
    obtain ⟨i, hi, x, hx⟩ := C.attained j
    exact ⟨i, hi, x, (congrArg log hx).le⟩
  return_gap := s.return_gap
  components := s.components
  detection := s.detection

theorem Spectrum.criterion (s : C.Spectrum) : s.periodic.oneRate ↔ Subexp C.envelope :=
  s.periodic.oneRate_iff fun _ x =>
    log_le_log (zero_lt_one.trans_le (distortion_ge_one _)) (C.dist_le_envelope x le_rfl)

end Cocycle

end OneSided
