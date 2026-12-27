module

public import OneSided.Cocycle
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
# One spectral modulus implies a zero periodic gap

Mathlib's complex Gelfand formula is applied to a return and its inverse.
A real return is compared with a complex operator through an isometric
linear embedding intertwining the operators. The power norm comparisons
are proved from this one-step relation. No diagonalizability is required.
-/

@[expose] public section

namespace OneSided

open Function MeasureTheory Filter Real
open scoped Topology

section Algebra

variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [Nontrivial A]

/-- Every spectral value of this operator has the same absolute value. -/
def SingleModulus (a : A) : Prop :=
  ∀ z ∈ spectrum ℂ a, ∀ w ∈ spectrum ℂ a, ‖z‖ = ‖w‖

private theorem radius_witness (U : Aˣ) :
    ∃ z ∈ spectrum ℂ (U : A), 0 < ‖z‖ ∧ gelfandRadius (U : A) = ‖z‖ := by
  obtain ⟨z, hz, he⟩ := spectrum.exists_nnNorm_eq_spectralRadius (U : A)
  have hn : z ≠ 0 := fun h => U.zero_notMem_spectrum ℂ (h ▸ hz)
  refine ⟨z, hz, norm_pos_iff.mpr hn, ?_⟩
  rw [spectrum.spectralRadius_eq_gelfandRadius] at he
  have h := congrArg ENNReal.toReal he
  rw [ENNReal.coe_toReal, ENNReal.toReal_ofReal (gelfandRadius_nonneg _)] at h
  exact h.symm

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
private theorem rate_log_norm (U : Aˣ) (hr : 0 < gelfandRadius (U : A)) :
    Tendsto (fun n : ℕ => log ‖(U : A) ^ n‖ / (n : ℝ)) atTop
      (𝓝 (log (gelfandRadius (U : A)))) := by
  refine ((tendsto_gelfandRadius (U : A)).log hr.ne').congr' (.of_forall fun n => ?_)
  simp only [log_rpow (norm_pos_iff.mpr (U.isUnit.pow n).ne_zero), div_eq_inv_mul]

/-- The two exponential rates cancel, including in the presence of
nontrivial Jordan blocks. -/
theorem SingleModulus.gap {U : Aˣ} (h : SingleModulus (U : A)) :
    Tendsto (fun n : ℕ =>
      log (‖(U : A) ^ n‖ * ‖(↑U⁻¹ : A) ^ n‖) / (n : ℝ)) atTop (𝓝 0) := by
  obtain ⟨x, hx, hxpos, hfx⟩ := radius_witness U
  obtain ⟨y, hy, hypos, hiy⟩ := radius_witness U⁻¹
  have hyy : y⁻¹ ∈ spectrum ℂ (U : A) := by
    simpa only [inv_inv] using spectrum.inv₀_mem_inv hy
  have he := h x hx _ hyy
  rw [norm_inv] at he
  have ht := (rate_log_norm U (hfx.symm ▸ hxpos)).add
    (rate_log_norm U⁻¹ (hiy.symm ▸ hypos))
  rw [hfx, hiy, he, log_inv, neg_add_cancel] at ht
  refine ht.congr' (.of_forall fun n => ?_)
  simp only [log_mul (norm_ne_zero_iff.mpr (U.isUnit.pow n).ne_zero)
    (norm_ne_zero_iff.mpr ((U⁻¹).isUnit.pow n).ne_zero), add_div]

end Algebra

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- An isometric realization of the real operator in complex coordinates.
Every complex vector has a unique real and imaginary part. -/
def ComplexExtension (R : E ≃L[ℝ] E) (U : (F →L[ℂ] F)ˣ) : Prop :=
  letI := NormedSpace.restrictScalars ℝ ℂ F
  ∃ ι : E →ₗᵢ[ℝ] F, Semiconj ι R (U : F →L[ℂ] F) ∧
    Bijective (fun x : E × E => ι x.1 + Complex.I • ι x.2)

private theorem norm_power_le (R : E →L[ℝ] E) (U : F →L[ℂ] F)
    (ι : E → F) (hnorm : ∀ x, ‖ι x‖ = ‖x‖) (h : Semiconj ι R U) (n : ℕ) :
    ‖R ^ n‖ ≤ ‖U ^ n‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  have hint : ι ((R ^ n) x) = (U ^ n) (ι x) := by
    rw [pow_apply_eq_iterate, pow_apply_eq_iterate]
    exact h.iterate_right n x
  rw [← hnorm ((R ^ n) x), hint, ← hnorm x]
  exact (U ^ n).le_opNorm _

theorem ComplexExtension.compare {R : E ≃L[ℝ] E} {U : (F →L[ℂ] F)ˣ}
    (h : ComplexExtension R U) (n : ℕ) :
    ‖R.toContinuousLinearMap ^ n‖ * ‖R.symm.toContinuousLinearMap ^ n‖ ≤
      ‖(U : F →L[ℂ] F) ^ n‖ * ‖(↑U⁻¹ : F →L[ℂ] F) ^ n‖ := by
  let := NormedSpace.restrictScalars ℝ ℂ F
  obtain ⟨ι, hf, _⟩ := h
  have hi : Semiconj ι R.symm (↑U⁻¹ : F →L[ℂ] F) := by
    intro x
    have hv := hf (R.symm x)
    rw [R.apply_symm_apply] at hv
    conv_rhs => rw [hv]
    rw [← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self]
  exact mul_le_mul (norm_power_le _ _ ι ι.norm_map hf n)
    (norm_power_le _ _ ι ι.norm_map hi n) (norm_nonneg _) (norm_nonneg _)

/-- A complexification of a single return, with equal spectral moduli. -/
structure ComplexReturn (R : E ≃L[ℝ] E) where
  space : Type
  [normed : NormedAddCommGroup space]
  [vector : NormedSpace ℂ space]
  [complete : CompleteSpace space]
  [nontrivial : Nontrivial space]
  op : (space →L[ℂ] space)ˣ
  extension : ComplexExtension R op
  modulus : SingleModulus (op : space →L[ℂ] space)

attribute [instance] ComplexReturn.normed ComplexReturn.vector ComplexReturn.complete
  ComplexReturn.nontrivial

namespace Cocycle

variable {M : Type} [MetricSpace M] {g : M → M} (C : Cocycle g E)

/-- Each periodic return has a complexification with a single spectral
modulus. The value may vary from one periodic orbit to another. -/
def equalModuli : Prop := ∀ p k, 0 < k → IsPeriodicPt g k p →
  Nonempty (ComplexReturn (segment g C.step k p))

/-- Standard nonperiodic inputs. The first asserts identification of
the distortion exponent with that of an ergodic component. The second
approximates an ergodic distortion exponent by periodic exponents. -/
structure GapInputs : Prop where
  components :
    letI := borel M
    ∀ μ : ProbabilityMeasure M, MeasurePreserving g μ μ →
      ∀ᵐ x ∂(μ : Measure M), ∃ (ν : ProbabilityMeasure M) (a : ℝ),
        Ergodic g ν ∧ HasGap C.logDist x a ∧ ∀ᵐ y ∂(ν : Measure M), HasGap C.logDist y a
  approximation :
    letI := borel M
    ∀ ν : ProbabilityMeasure M, Ergodic g ν → ∀ a : ℝ,
      (∀ᵐ y ∂(ν : Measure M), HasGap C.logDist y a) →
      ∀ ε : ℝ, 0 < ε → ∃ (p : M) (k : ℕ) (b : ℝ),
        0 < k ∧ IsPeriodicPt g k p ∧ HasReturnGap C.logDist p k b ∧ |a - b| < ε

variable [Nontrivial E]

/-- The distortion of the real return powers is squeezed between one and
the product of the two complex power norms. -/
theorem zero_return_gap (he : C.equalModuli) (p : M) (k : ℕ)
    (hk : 0 < k) (hp : IsPeriodicPt g k p) : HasReturnGap C.logDist p k 0 := by
  obtain ⟨V⟩ := he p k hk hp
  have ht := V.modulus.gap.div_const (k : ℝ)
  rw [zero_div] at ht
  unfold HasReturnGap
  apply squeeze_zero _ _ ht
  · intro n
    exact div_nonneg (log_nonneg (distortion_ge_one _)) (Nat.cast_nonneg _)
  · intro n
    have hprod := V.extension.compare n
    obtain ⟨hf, hi⟩ := segment_return C.step hp n
    have hcomp : distortion (segment g C.step (k * n) p) ≤
        ‖(V.op : V.space →L[ℂ] V.space) ^ n‖ *
        ‖(↑V.op⁻¹ : V.space →L[ℂ] V.space) ^ n‖ := by
      unfold distortion
      rw [hf, hi]
      exact hprod
    have hle := log_le_log (zero_lt_one.trans_le (distortion_ge_one _)) hcomp
    rw [Nat.cast_mul, div_div, mul_comm (n : ℝ) (k : ℝ)]
    exact div_le_div_of_nonneg_right hle (by positivity)

/-- Upper and lower asymptotic norm rates of the actual real return. -/
noncomputable def upperRate (p : M) (k : ℕ) : ℝ :=
  log (gelfandRadius (segment g C.step k p).toContinuousLinearMap) / k

noncomputable def lowerRate (p : M) (k : ℕ) : ℝ :=
  -(log (gelfandRadius (segment g C.step k p).symm.toContinuousLinearMap) / k)

/-- The product of the two real Gelfand radii is at least one. Taking
logarithms in their defining limits identifies the gap of the return. -/
theorem return_formula (p : M) (k : ℕ) (hp : IsPeriodicPt g k p) :
    HasReturnGap C.logDist p k (C.upperRate p k - C.lowerRate p k) := by
  let T := (segment g C.step k p).toContinuousLinearMap
  let S := (segment g C.step k p).symm.toContinuousLinearMap
  have hpowers (n : ℕ) :
      distortion (segment g C.step (k * n) p) = ‖T ^ n‖ * ‖S ^ n‖ := by
    obtain ⟨hf, hi⟩ := segment_return C.step hp n
    unfold distortion
    rw [hf, hi]
  have hprod (n : ℕ) : 1 ≤ ‖T ^ n‖ * ‖S ^ n‖ :=
    (distortion_ge_one _).trans (hpowers n).le
  have hlim : 1 ≤ gelfandRadius T * gelfandRadius S := by
    apply ge_of_tendsto ((tendsto_gelfandRadius T).mul (tendsto_gelfandRadius S))
    refine .of_forall fun n => ?_
    rw [← Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    exact Real.one_le_rpow (hprod n) (by positivity)
  have hT := pos_of_mul_pos_left (zero_lt_one.trans_le hlim) (gelfandRadius_nonneg _)
  have hS := pos_of_mul_pos_right (zero_lt_one.trans_le hlim) (gelfandRadius_nonneg _)
  have ht := (((tendsto_gelfandRadius T).log hT.ne').add
    ((tendsto_gelfandRadius S).log hS.ne')).div_const (k : ℝ)
  rw [add_div] at ht
  unfold HasReturnGap lowerRate upperRate
  rw [sub_neg_eq_add]
  refine ht.congr' (.of_forall fun n => ?_)
  have ht' := pos_of_mul_pos_left (zero_lt_one.trans_le (hprod n)) (norm_nonneg _)
  have hs' := pos_of_mul_pos_right (zero_lt_one.trans_le (hprod n)) (norm_nonneg _)
  simp only [logDist, hpowers, log_rpow ht', log_rpow hs', log_mul ht'.ne' hs'.ne',
    Nat.cast_mul]
  ring

/-- Realize the periodic data from the cocycle. Only the two ergodic
inputs are needed here, even when the return moduli differ. -/
noncomputable def spectrumData (s : C.GapInputs) : C.Spectrum where
  lo := C.lowerRate
  hi := C.upperRate
  return_gap p k _ hp := C.return_formula p k hp
  components := s.components
  detection := by
    let := borel M
    intro ν hν a ha hy
    obtain ⟨p,k,b,hk,hpk,hb,hε⟩ := s.approximation ν hν a hy a ha
    exact ⟨p,k,b,hk,hpk,hb,by linarith only [(abs_lt.mp hε).2]⟩

/-- The periodic criterion for the running envelope, with no assumption
on the limit of the distortion of return powers. -/
theorem subexp_of_equalModuli [CompactSpace M] [Nonempty M]
    (s : C.GapInputs) (he : C.equalModuli) : Subexp C.envelope := by
  apply (C.spectrumData s).criterion.mp
  intro p k hk hp
  have hgap := tendsto_nhds_unique (C.return_formula p k hp) (C.zero_return_gap he p k hk hp)
  exact (sub_eq_zero.mp hgap).symm

end Cocycle

end OneSided
