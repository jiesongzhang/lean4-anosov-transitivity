module

public import OneSided.Distortion
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The geometric mean between the two speeds of a cocycle

Haar volume of the image of the unit ball bounds the absolute determinant
of an invertible operator by its norm raised to the dimension. Applying the
same argument to the inverse supplies the lower bound. This works for any
finite-dimensional real normed model and does not require an inner product.
-/

@[expose] public section

open Function Real MeasureTheory Metric Set
namespace OneSided

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace LinearSpeed

noncomputable def upper (T : E ≃L[ℝ] E) := ‖T.toContinuousLinearMap‖

noncomputable def lower (T : E ≃L[ℝ] E) := (upper T.symm)⁻¹

/-- Log of the geometric mean, normalized by the actual dimension. -/
noncomputable def logJac (T : E ≃L[ℝ] E) : ℝ :=
  log |LinearMap.det (T : E →ₗ[ℝ] E)| / Module.finrank ℝ E

theorem logJac_trans (T U : E ≃L[ℝ] E) :
    logJac (T.trans U) = logJac T + logJac U := by
  have ht : LinearMap.det (T : E →ₗ[ℝ] E) ≠ 0 := T.toLinearEquiv.isUnit_det'.ne_zero
  have hu : LinearMap.det (U : E →ₗ[ℝ] E) ≠ 0 := U.toLinearEquiv.isUnit_det'.ne_zero
  unfold logJac
  rw [show ((T.trans U) : E →ₗ[ℝ] E) = (U : E →ₗ[ℝ] E).comp (T : E →ₗ[ℝ] E) from rfl,
    LinearMap.det_comp, abs_mul, log_mul (abs_ne_zero.mpr hu) (abs_ne_zero.mpr ht),
    add_div, add_comm]

theorem logJac_symm (T : E ≃L[ℝ] E) : logJac T.symm = -logJac T := by
  have he : LinearMap.det (T.symm : E →ₗ[ℝ] E) =
      (LinearMap.det (T : E →ₗ[ℝ] E))⁻¹ := LinearEquiv.det_coe_symm T.toLinearEquiv
  unfold logJac
  rw [he, abs_inv, log_inv, neg_div]

variable [Nontrivial E]

theorem upper_pos (T : E ≃L[ℝ] E) : 0 < upper T :=
  norm_pos_iff.mpr T.toUnit.isUnit.ne_zero

theorem lower_pos (T : E ≃L[ℝ] E) : 0 < lower T := inv_pos.mpr (upper_pos T.symm)

theorem spread (T : E ≃L[ℝ] E) {D : ℝ} (h : distortion T ≤ D) :
    upper T ≤ D * lower T := by
  rw [lower, ← div_eq_mul_inv, le_div_iff₀ (upper_pos _)]
  exact h

theorem norm_lower (T : E ≃L[ℝ] E) (v : E) :
    lower T * ‖v‖ ≤ ‖T v‖ := by
  rw [lower, inv_mul_le_iff₀ (upper_pos _)]
  simpa only [upper, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
    using! T.symm.toContinuousLinearMap.le_opNorm (T v)

variable [FiniteDimensional ℝ E]

/-- Use only inclusion of the unit ball image in a ball of radius `‖T‖`. -/
theorem det_bound (T : E ≃L[ℝ] E) :
    |LinearMap.det (T : E →ₗ[ℝ] E)| ≤ upper T ^ Module.finrank ℝ E := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  have hsub : T '' ball (0 : E) 1 ⊆ ball 0 (upper T) := by
    rintro _ ⟨v,hv,rfl⟩
    rw [mem_ball,dist_zero_right] at hv ⊢
    exact (T.toContinuousLinearMap.le_opNorm v).trans_lt
      (mul_lt_of_lt_one_right (upper_pos T) hv)
  have h := measure_mono (μ := μ) hsub
  rw [μ.addHaar_image_continuousLinearEquiv,μ.addHaar_ball_of_pos _ (upper_pos T)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (pow_nonneg (upper_pos T).le _)).mp
    ((ENNReal.mul_le_mul_iff_left (measure_ball_pos _ _ zero_lt_one).ne'
      measure_ball_lt_top.ne).mp h)

theorem mean_le (T : E ≃L[ℝ] E) : exp (logJac T) ≤ upper T := by
  have ht : LinearMap.det (T : E →ₗ[ℝ] E) ≠ 0 := T.toLinearEquiv.isUnit_det'.ne_zero
  have hd : 0 < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  rw [← le_log_iff_exp_le (upper_pos T), logJac, div_le_iff₀ hd, mul_comm, ← log_pow]
  exact log_le_log (abs_pos.mpr ht) (det_bound T)

theorem le_mean (T : E ≃L[ℝ] E) : lower T ≤ exp (logJac T) := by
  have h := mean_le T.symm
  rw [logJac_symm,exp_neg] at h
  exact (inv_le_comm₀ (upper_pos _) (exp_pos _)).mpr h

end LinearSpeed

namespace Cocycle

variable {M : Type} [MetricSpace M] {f : M → M} (C : Cocycle f E)

/-- Product over `k` successive blocks, each of length `N`. -/
def block (N k : ℕ) (x : M) := segment f C.step (N*k) x

theorem block_succ (N k : ℕ) (x : M) :
    C.block N (k+1) x = (C.block N 1 x).trans (C.block N k (f^[N] x)) := by
  unfold block
  rw [Nat.mul_succ, Nat.add_comm, segment_add, Nat.mul_one]

/-- The scalar Jacobian for the dynamics sampled every `N` steps. -/
noncomputable def blockJac (N : ℕ) (x : M) : ℝ := LinearSpeed.logJac (C.block N 1 x)

theorem block_logJac (N k : ℕ) (x : M) :
    LinearSpeed.logJac (C.block N k x) =
      ∑ i ∈ Finset.range k, C.blockJac N ((f^[N])^[i] x) := by
  induction k generalizing x with
  | zero =>
    rw [Finset.sum_range_zero]
    change LinearSpeed.logJac (segment f C.step (N*0) x) = 0
    rw [Nat.mul_zero,segment,LinearSpeed.logJac]
    change log |LinearMap.det (LinearMap.id : E →ₗ[ℝ] E)| / _ = 0
    rw [LinearMap.det_id,abs_one,log_one,zero_div]
  | succ k ih =>
    rw [block_succ,LinearSpeed.logJac_trans,ih, Finset.sum_range_succ', add_comm]
    simp only [iterate_succ_apply, iterate_zero_apply,blockJac]

end Cocycle
end OneSided
