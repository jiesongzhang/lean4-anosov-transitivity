module

public import OneSided.Periodic
public import OneSided.Distortion

/-!
# Periodic returns of a linear cocycle

This extension to `Distortion` is used only on the periodic route.
-/

@[expose] public section

namespace OneSided

open Function MeasureTheory Filter Set Real

variable {M E : Type} [MetricSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : M → M}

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

namespace Cocycle

variable (C : Cocycle g E) [Nontrivial E] [CompactSpace M] [Nonempty M]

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
