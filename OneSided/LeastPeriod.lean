module

public import OneSided.Gelfand

/-!
# Least periods and arbitrary returns

The least-period hypothesis is equivalent to the condition on every
positive return. For the growth estimate one may even check a single
positive return at each periodic point, since any two returns have
common multiples.
-/

@[expose] public section

namespace OneSided

open Function Filter Real
open scoped Topology

theorem SingleModulus.pow {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {a : A} (h : SingleModulus a) (n : ℕ) : SingleModulus (a ^ n) := by
  unfold SingleModulus
  rw [spectrum.map_pow]
  rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
  simp only [norm_pow, h z hz w hw]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The same complex coordinates work for each power of the return. -/
def ComplexReturn.power {R S : E ≃L[ℝ] E} (V : ComplexReturn R) (n : ℕ)
    (hS : S.toContinuousLinearMap = R.toContinuousLinearMap ^ n) : ComplexReturn S where
  space := V.space
  op := V.op ^ n
  extension := by
    let := NormedSpace.restrictScalars ℝ ℂ V.space
    obtain ⟨ι, hint, hspan⟩ := V.extension
    refine ⟨ι, ?_, hspan⟩
    intro x
    change ι (S.toContinuousLinearMap x) =
      (↑(V.op ^ n) : V.space →L[ℂ] V.space) (ι x)
    rw [hS, Units.val_pow_eq_pow_val, pow_apply_eq_iterate, pow_apply_eq_iterate]
    exact hint.iterate_right n x
  modulus := by
    rw [Units.val_pow_eq_pow_val]
    exact V.modulus.pow n

namespace Cocycle

variable {M : Type} [MetricSpace M] {g : M → M} (C : Cocycle g E)

/-- The hypothesis on the least positive period. -/
def leastPeriodModuli : Prop :=
  ∀ p ∈ periodicPts g, Nonempty (ComplexReturn (segment g C.step (minimalPeriod g p) p))

/-- The return to be tested may be chosen separately at each periodic point. -/
def oneReturn : Prop :=
  ∀ p ∈ periodicPts g, ∃ k : ℕ, 0 < k ∧ IsPeriodicPt g k p ∧
    Nonempty (ComplexReturn (segment g C.step k p))

theorem leastPeriodModuli_iff : C.leastPeriodModuli ↔ C.equalModuli := by
  constructor
  · intro h p k hk hp
    obtain ⟨V⟩ := h p (mk_mem_periodicPts hk hp)
    obtain ⟨n, hn⟩ := hp.minimalPeriod_dvd
    rw [hn]
    exact ⟨V.power n (segment_return C.step (isPeriodicPt_minimalPeriod g p) n).1⟩
  · intro h p hp
    exact h p _ (minimalPeriod_pos_of_mem_periodicPts hp) (isPeriodicPt_minimalPeriod g p)

variable [Nontrivial E]

/-- Pass to common multiples of the chosen return and a return whose
asymptotic gap is to be controlled. -/
theorem oneReturn_gap (ho : C.oneReturn) (p : M) (k : ℕ)
    (hk : 0 < k) (hp : IsPeriodicPt g k p) : C.upperRate p k = C.lowerRate p k := by
  obtain ⟨l, hl, hpl, ⟨V⟩⟩ := ho p (mk_mem_periodicPts hk hp)
  have hT (i : ℕ) (hi : 0 < i) : Tendsto (fun n : ℕ => i * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hi) tendsto_id
  have hreal := C.return_formula p k hp
  unfold HasReturnGap at hreal
  have hcomplex := (V.modulus.gap.div_const (l : ℝ)).comp (hT k hk)
  rw [zero_div] at hcomplex
  apply sub_eq_zero.mp
  apply tendsto_nhds_unique (hreal.comp (hT l hl))
  apply squeeze_zero _ _ hcomplex
  · intro n
    exact div_nonneg (log_nonneg (distortion_ge_one _)) (Nat.cast_nonneg _)
  · intro n
    have hcomp := V.extension.compare (k * n)
    obtain ⟨hf, hi⟩ := segment_return C.step hpl (k * n)
    rw [← hf, ← hi] at hcomp
    have hlog := log_le_log (zero_lt_one.trans_le (distortion_ge_one _)) hcomp
    simp only [Function.comp_apply, Nat.mul_left_comm k l, Nat.cast_mul, div_div]
    rw [mul_comm ((k : ℝ) * n) (l : ℝ), mul_left_comm (k : ℝ) (l : ℝ)]
    exact div_le_div_of_nonneg_right hlog (by positivity)

variable [CompactSpace M] [Nonempty M]

theorem subexp_of_oneReturn (s : C.GapInputs) (ho : C.oneReturn) : Subexp C.envelope := by
  apply (C.spectrumData s).criterion.mp
  exact fun p k hk hp => (C.oneReturn_gap ho p k hk hp).symm

theorem subexp_of_leastPeriodModuli (s : C.GapInputs) (hp : C.leastPeriodModuli) :
    Subexp C.envelope :=
  C.subexp_of_equalModuli s (C.leastPeriodModuli_iff.mp hp)

end Cocycle

end OneSided
