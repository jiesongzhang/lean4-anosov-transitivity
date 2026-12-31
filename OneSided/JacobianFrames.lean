module

public import OneSided.StableJacobian
public import OneSided.LocalFrames

/-!
# Scalar regularity from one-step matrices in moving frames

The variation of the normalized log determinant is bounded by
the difference of the two operators times the larger inverse norm.
This estimate follows by applying the volume bound to a relative
operator, without differentiating the determinant or requiring a
continuous choice of global coordinates.
-/

@[expose] public section

open Filter Function Set Topology Real
namespace OneSided

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace LinearSpeed

variable [Nontrivial E] [FiniteDimensional ℝ E]

theorem logJac_upper (T : E ≃L[ℝ] E) : logJac T ≤ upper T - 1 :=
  ((le_log_iff_exp_le (upper_pos T)).mpr (mean_le T)).trans
    (log_le_sub_one_of_pos (upper_pos T))

theorem logJac_isometry (P : E ≃ₗᵢ[ℝ] E) : logJac P.toContinuousLinearEquiv = 0 := by
  have h (Q : E ≃ₗᵢ[ℝ] E) : logJac Q.toContinuousLinearEquiv ≤ 0 := by
    apply (logJac_upper _).trans
    apply sub_nonpos.mpr
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖Q x‖ ≤ _
    rw [Q.norm_map,one_mul]
  have hi : logJac P.toContinuousLinearEquiv.symm ≤ 0 := h P.symm
  rw [logJac_symm] at hi
  exact le_antisymm (h P) (neg_nonpos.mp hi)

theorem logJac_inFrames (P Q : E ≃ₗᵢ[ℝ] E) (T : E ≃L[ℝ] E) :
    logJac (FiberCocycle.inFrames P Q T) = logJac T := by
  rw [FiberCocycle.inFrames,logJac_trans,logJac_trans,
    logJac_isometry,logJac_isometry,zero_add,add_zero]

/-- Apply the determinant estimate to `U⁻¹ ∘ T = id + U⁻¹ ∘ (T - U)`. -/
theorem logJac_sub_le (T U : E ≃L[ℝ] E) :
    logJac T - logJac U ≤ upper U.symm *
      ‖T.toContinuousLinearMap - U.toContinuousLinearMap‖ := by
  have he : (T.trans U.symm).toContinuousLinearMap =
      ContinuousLinearMap.id ℝ E + U.symm.toContinuousLinearMap.comp
        (T.toContinuousLinearMap - U.toContinuousLinearMap) := by
    ext v
    simp
  have h := logJac_upper (T.trans U.symm)
  rw [logJac_trans, logJac_symm, ← sub_eq_add_neg, upper, he] at h
  apply h.trans
  rw [sub_le_iff_le_add', ← ContinuousLinearMap.norm_id (𝕜 := ℝ) (E := E)]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (ContinuousLinearMap.opNorm_comp_le _ _))

theorem logJac_abs_sub_le (T U : E ≃L[ℝ] E) {H : ℝ}
    (ht : upper T.symm ≤ H) (hu : upper U.symm ≤ H) :
    |logJac T - logJac U| ≤ H * ‖T.toContinuousLinearMap - U.toContinuousLinearMap‖ := by
  rw [abs_sub_le_iff]
  refine ⟨(logJac_sub_le _ _).trans (mul_le_mul_of_nonneg_right hu (norm_nonneg _)), ?_⟩
  rw [norm_sub_rev]
  exact (logJac_sub_le _ _).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))

end LinearSpeed

variable [MetricSpace M] {f : M → M}

namespace Cocycle

open LinearSpeed FiberCocycle

/-- The same pair of endpoint charts is used at the two points. The
choice of charts may vary with the reference point. -/
structure StepCharts (C : Cocycle f E) where
  J : M → M → E ≃ₗᵢ[ℝ] E
  α : ℝ
  L : ℝ
  ρ : ℝ
  positive : 0 < α
  nonneg : 0 ≤ L
  radius : 0 < ρ
  holder : ∀ x y, dist x y < ρ →
    ‖(inFrames (J x y) (J (f x) (f y)) (C.step y)).toContinuousLinearMap -
      (inFrames (J x x) (J (f x) (f x)) (C.step x)).toContinuousLinearMap‖ ≤ L * dist x y ^ α

namespace StepCharts

variable {C : Cocycle f E} (H : C.StepCharts)

theorem regular : ContinuousInFrames (V := fun _ => E) (g := f) C.step H.J := by
  intro x
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hd : Tendsto (fun y => dist y x) (𝓝 x) (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp tendsto_id
  have hl : Tendsto (fun y => H.L * dist y x ^ H.α) (𝓝 x) (𝓝 0) := by
    simpa only [mul_zero] using (hd.rpow_const_nhds_zero H.positive).const_mul H.L
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hl
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [hd.eventually_lt_const H.radius] with y hy
  rw [dist_eq_norm,dist_comm y x]
  exact H.holder x y ((dist_comm _ _).trans_lt hy)

theorem framed_segment (C : Cocycle f E) (n : ℕ) (x : M) :
    along (V := fun _ => E) f C.step n x = segment f C.step n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [along,ih,Nat.add_comm n 1,segment_add]
    rfl

include H in
theorem norm_cont (N k : ℕ) : Continuous fun x => upper (C.block N k x) := by
  simpa only [block,upper,framed_segment] using! H.regular.norm C.continuous (N*k)

variable [FiniteDimensional ℝ E]

include H in
theorem inverse_norm_cont : Continuous fun x => upper (C.step x).symm := by
  have he (x : M) : along (V := fun _ => E) f C.step 1 x = C.step x := rfl
  simpa only [upper,he] using! H.regular.inverse_norm C.continuous 1

variable [Nontrivial E]

theorem step_variation {x y : M} (hxy : dist x y < H.ρ)
    {K : ℝ} (hK : ∀ z, upper (C.step z).symm ≤ K) :
    |logJac (C.step x) - logJac (C.step y)| ≤ K * H.L * dist x y ^ H.α := by
  let T (z : M) := inFrames (H.J x z) (H.J (f x) (f z)) (C.step z)
  have ht (z : M) : upper (T z).symm ≤ K := by
    change upper (inFrames (H.J (f x) (f z)) (H.J x z) (C.step z).symm) ≤ K
    rw [upper,inFrames_norm]
    exact hK _
  rw [abs_sub_comm, ← logJac_inFrames (H.J x x) (H.J (f x) (f x)) (C.step x),
    ← logJac_inFrames (H.J x y) (H.J (f x) (f y)) (C.step y), mul_assoc]
  exact (logJac_abs_sub_le (T y) (T x) (ht y) (ht x)).trans
    (mul_le_mul_of_nonneg_left (H.holder x y hxy) ((upper_pos _).le.trans (hK x)))

variable [CompactSpace M]

include H in
omit [Nontrivial E] in
theorem bounds : ∃ K : ℝ, 0 < K ∧ (∀ x, upper (C.step x) ≤ K) ∧
    ∀ x, upper (C.step x).symm ≤ K := by
  have he (x : M) : C.block 1 1 x = C.step x := rfl
  have hc : Continuous fun x => upper (C.step x) := by
    simpa only [he] using H.norm_cont 1 1
  obtain ⟨K,hK⟩ := (isCompact_range hc).bddAbove
  obtain ⟨L,hL⟩ := (isCompact_range H.inverse_norm_cont).bddAbove
  exact ⟨max 1 (max K L),zero_lt_one.trans_le (le_max_left _ _),
    fun x => (hK (mem_range_self x)).trans ((le_max_left _ _).trans (le_max_right _ _)),
    fun x => (hL (mem_range_self x)).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

/-- The local chart bound gives a global Hölder constant for the normalized
scalar Jacobian. On distant pairs use boundedness of both speeds. -/
theorem jacobian_holder :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x y, |logJac (C.step x) - logJac (C.step y)| ≤
      K * dist x y ^ H.α := by
  obtain ⟨K,hK,hf,hi⟩ := H.bounds
  have hbound (x) : |logJac (C.step x)| ≤ K := by
    have h (T : E ≃L[ℝ] E) (ht : upper T ≤ K) : logJac T ≤ K :=
      (logJac_upper T).trans ((sub_le_self _ zero_le_one).trans ht)
    have h₁ := h _ (hi x)
    rw [logJac_symm,neg_le] at h₁
    exact abs_le.mpr ⟨h₁,h _ (hf x)⟩
  refine ⟨max (K * H.L) ((K+K) / H.ρ ^ H.α),
    (mul_nonneg hK.le H.nonneg).trans (le_max_left _ _),fun x y => ?_⟩
  rcases lt_or_ge (dist x y) H.ρ with h | h
  · exact (H.step_variation h hi).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg _))
  apply ((abs_sub _ _).trans (add_le_add (hbound x) (hbound y))).trans
  have hp := Real.rpow_pos_of_pos H.radius H.α
  calc
    _ = (K+K) / H.ρ ^ H.α * H.ρ ^ H.α := (div_mul_cancel₀ _ hp.ne').symm
    _ ≤ _ := mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow H.radius.le h H.positive.le)
      hp.le ((mul_nonneg hK.le H.nonneg).trans (le_max_left _ _))

end StepCharts
end Cocycle
end OneSided
