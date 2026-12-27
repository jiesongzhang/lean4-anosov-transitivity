module

public import OneSided.Subexponential

/-!
# Independence of stable distortion growth from the choice of frame

A change of coordinates along an orbit cancels at every intermediate
point. Only the condition numbers at the two endpoints enter the distortion
bound. Uniform bounds on the individual norms are sufficient but unnecessary.
No continuity or measurability of the change of coordinates is used.
-/

@[expose] public section

namespace OneSided.Cocycle

open Function Real

variable {M E F H : Type} [MetricSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {g : M → M}

/-- The pointwise coordinate changes intertwine the two generators. -/
structure FrameChange (C : Cocycle g E) (D : Cocycle g F) where
  J : M → E ≃L[ℝ] F
  intertwine : ∀ x z, J (g x) (C.step x z) = D.step x (J x z)

namespace FrameChange

/-- Condition number for an isomorphism between different model fibers. -/
noncomputable def condition (A : E ≃L[ℝ] F) : ℝ :=
  ‖A.toContinuousLinearMap‖ * ‖A.symm.toContinuousLinearMap‖

theorem condition_nonneg (A : E ≃L[ℝ] F) : 0 ≤ condition A :=
  mul_nonneg (norm_nonneg _) (norm_nonneg _)

theorem condition_symm (A : E ≃L[ℝ] F) : condition A.symm = condition A :=
  mul_comm _ _

theorem condition_trans (A : E ≃L[ℝ] F) (B : F ≃L[ℝ] H) :
    condition (A.trans B) ≤ condition A * condition B := by
  have hf := B.toContinuousLinearMap.opNorm_comp_le A.toContinuousLinearMap
  have hr := A.symm.toContinuousLinearMap.opNorm_comp_le B.symm.toContinuousLinearMap
  unfold condition
  apply (mul_le_mul hf hr (norm_nonneg _) (by positivity)).trans
  exact le_of_eq (by ring)

theorem condition_le_one_of_isometry (A : E ≃L[ℝ] F) (h : Isometry A) : condition A ≤ 1 := by
  have hnorm (z : E) : ‖A z‖ = ‖z‖ := by
    simpa only [map_zero, dist_zero_right] using h.dist_eq z 0
  have hf : ‖A.toContinuousLinearMap‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    rw [one_mul]
    exact (hnorm z).le
  have hi : ‖A.symm.toContinuousLinearMap‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    rw [one_mul]
    exact (hnorm (A.symm z)).symm.le.trans (by rw [A.apply_symm_apply])
  exact (mul_le_mul hf hi (norm_nonneg _) zero_le_one).trans (by rw [one_mul])

variable {C : Cocycle g E} {D : Cocycle g F} (T : FrameChange C D)

/-- Reverse the change of coordinates. -/
def symm : FrameChange D C where
  J x := (T.J x).symm
  intertwine x z := by
    apply (T.J (g x)).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, T.intertwine,
      ContinuousLinearEquiv.apply_symm_apply]

theorem segment_apply (n : ℕ) (x : M) (z : E) :
    T.J (g^[n] x) (segment g C.step n x z) = segment g D.step n x (T.J x z) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [segment, ContinuousLinearEquiv.trans_apply, iterate_succ_apply', T.intertwine, ih]

theorem segment_eq (n : ℕ) (x : M) :
    segment g D.step n x = ((T.J x).symm.trans (segment g C.step n x)).trans (T.J (g^[n] x)) := by
  ext z
  simp only [ContinuousLinearEquiv.trans_apply, T.segment_apply,
    ContinuousLinearEquiv.apply_symm_apply]

/-- The two factors come solely from the endpoints. -/
theorem distortion_le (n : ℕ) (x : M) :
    distortion (segment g D.step n x) ≤
      condition (T.J x) * condition (T.J (g^[n] x)) * distortion (segment g C.step n x) := by
  rw [T.segment_eq]
  refine (condition_trans _ _).trans ?_
  refine (mul_le_mul_of_nonneg_right (condition_trans _ _) (condition_nonneg _)).trans ?_
  rw [condition_symm, mul_right_comm]
  exact le_rfl

theorem distortion_le_sq {L : ℝ} (hL : ∀ x, condition (T.J x) ≤ L) (n : ℕ) (x : M) :
    distortion (segment g D.step n x) ≤ L ^ 2 * distortion (segment g C.step n x) := by
  rw [sq]
  refine (T.distortion_le n x).trans (mul_le_mul_of_nonneg_right ?_ (condition_nonneg _))
  exact mul_le_mul (hL _) (hL _) (condition_nonneg _) ((condition_nonneg _).trans (hL x))

theorem distortion_eq_of_isometry (h : ∀ x, Isometry (T.J x)) (n : ℕ) (x : M) :
    distortion (segment g D.step n x) = distortion (segment g C.step n x) := by
  have hL (y : M) := condition_le_one_of_isometry (T.J y) (h y)
  have hI (y : M) : condition (T.symm.J y) ≤ 1 :=
    (condition_symm (T.J y)).le.trans (hL y)
  exact le_antisymm (by simpa using T.distortion_le_sq hL n x)
    (by simpa using T.symm.distortion_le_sq hI n x)

theorem envelope_eq_of_isometry (h : ∀ x, Isometry (T.J x)) (n : ℕ) :
    D.envelope n = C.envelope n := by
  simp only [envelope, values, T.distortion_eq_of_isometry h]

theorem condition_le_sq {K : ℝ}
    (hJ : ∀ x, ‖(T.J x).toContinuousLinearMap‖ ≤ K)
    (hI : ∀ x, ‖(T.J x).symm.toContinuousLinearMap‖ ≤ K) (x : M) :
    condition (T.J x) ≤ K ^ 2 := by
  rw [sq]
  exact mul_le_mul (hJ x) (hI x) (norm_nonneg _) ((norm_nonneg _).trans (hJ x))

theorem distortion_le_fourth {K : ℝ}
    (hJ : ∀ x, ‖(T.J x).toContinuousLinearMap‖ ≤ K)
    (hI : ∀ x, ‖(T.J x).symm.toContinuousLinearMap‖ ≤ K) (n : ℕ) (x : M) :
    distortion (segment g D.step n x) ≤ K ^ 4 * distortion (segment g C.step n x) := by
  simpa only [← pow_mul, Nat.reduceMul] using T.distortion_le_sq (T.condition_le_sq hJ hI) n x

/-- Isometric frames preserve the exact distortion supremum at every time. -/
theorem Ks_eq_of_isometry (h : ∀ x, Isometry (T.J x)) (n : ℕ) :
    D.Ks n = C.Ks n := by
  simp only [Ks, T.distortion_eq_of_isometry h]

theorem equation11_iff_of_isometry (h : ∀ x, Isometry (T.J x)) :
    C.Equation11 ↔ D.Equation11 := by
  simp only [Equation11, T.Ks_eq_of_isometry h]

variable [CompactSpace M] [Nonempty M]

theorem Ks_le_sq {L : ℝ} (hL : ∀ x, condition (T.J x) ≤ L) (n : ℕ) :
    D.Ks n ≤ L ^ 2 * C.Ks n := by
  obtain ⟨x,hx⟩ := D.Ks_attained n
  rw [hx]
  exact (T.distortion_le_sq hL n x).trans
    (mul_le_mul_of_nonneg_left (C.le_Ks n x) (sq_nonneg L))

theorem envelope_le_sq {L : ℝ} (hL : ∀ x, condition (T.J x) ≤ L) (n : ℕ) :
    D.envelope n ≤ L ^ 2 * C.envelope n := by
  obtain ⟨i,hi,x,hx⟩ := D.attained n
  rw [hx]
  exact (T.distortion_le_sq hL i x).trans
    (mul_le_mul_of_nonneg_left (C.dist_le_envelope x hi) (sq_nonneg L))

variable [Nontrivial F]

theorem log_Ks_le {L : ℝ} (hL : ∀ x, condition (T.J x) ≤ L) (n : ℕ) :
    log (D.Ks n) ≤ log (L ^ 2) + log (C.Ks n) := by
  have hd := zero_lt_one.trans_le (D.Ks_lower n)
  have he := T.Ks_le_sq hL n
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp (hd.trans_le he).ne'
  exact (log_le_log hd he).trans (log_mul h₁ h₂).le

theorem subexp {L : ℝ} (hL : ∀ x, condition (T.J x) ≤ L)
    (h : Subexp C.envelope) : Subexp D.envelope := by
  intro δ hδ
  obtain ⟨A,hA⟩ := h δ hδ
  refine ⟨log (L ^ 2) + A,fun n => ?_⟩
  have hd := zero_lt_one.trans_le (D.envelope_lower n)
  have he := T.envelope_le_sq hL n
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp (hd.trans_le he).ne'
  exact (log_le_log hd he).trans (by
    rw [log_mul h₁ h₂, add_assoc]
    exact add_le_add le_rfl (hA n))

variable [Nontrivial E]

/-- Uniform additive error before division by the elapsed time. -/
theorem log_Ks_sub_le {L : ℝ} (hL : ∀ x, condition (T.J x) ≤ L) (n : ℕ) :
    |log (D.Ks n) - log (C.Ks n)| ≤ log (L ^ 2) := by
  have hI (x : M) : condition (T.symm.J x) ≤ L :=
    (condition_symm (T.J x)).le.trans (hL x)
  exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add.mpr (T.log_Ks_le hL n),
    sub_le_iff_le_add.mpr (T.symm.log_Ks_le hI n)⟩

/-- Bounded condition numbers suffice for invariance, even if neither
the frame norms nor their inverse norms are individually bounded. -/
theorem equation11_iff_of_condition {L : ℝ} (hL : ∀ x, condition (T.J x) ≤ L) :
    C.Equation11 ↔ D.Equation11 := by
  have hI (x : M) : condition (T.symm.J x) ≤ L :=
    (condition_symm (T.J x)).le.trans (hL x)
  rw [C.equation11_iff, D.equation11_iff]
  exact ⟨T.subexp hL, T.symm.subexp hI⟩

/-- Equation (1.1) is independent of uniformly equivalent fiber metrics. -/
theorem equation11_iff {K : ℝ}
    (hJ : ∀ x, ‖(T.J x).toContinuousLinearMap‖ ≤ K)
    (hI : ∀ x, ‖(T.J x).symm.toContinuousLinearMap‖ ≤ K) :
    C.Equation11 ↔ D.Equation11 :=
  T.equation11_iff_of_condition (T.condition_le_sq hJ hI)

end FrameChange
end OneSided.Cocycle
