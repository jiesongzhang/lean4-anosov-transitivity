module

public import OneSided.ConeAssembly

/-!
# Local comparison of conjugation cocycles

A label at the reference point selects an isometric change of coordinates
on the comparison fiber. The two ends of a step can use different labels.
Only the resulting local estimate is needed. The labels are measurable so
that recurrence can be imposed within a single choice of coordinates.
-/

@[expose] public section

namespace OneSided

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a set with uniformly bounded inverses, a forward operator estimate
controls the inverses by the resolvent identity. -/
theorem norm_inverse_sub_le (A D : E ≃L[ℝ] E) {K : ℝ}
    (ha : ‖A.symm.toContinuousLinearMap‖ ≤ K)
    (hd : ‖D.symm.toContinuousLinearMap‖ ≤ K) :
    ‖A.symm.toContinuousLinearMap - D.symm.toContinuousLinearMap‖ ≤
      K * (‖A.toContinuousLinearMap - D.toContinuousLinearMap‖ * K) := by
  have h : A.symm.toContinuousLinearMap - D.symm.toContinuousLinearMap =
      A.symm.toContinuousLinearMap.comp
        ((D.toContinuousLinearMap - A.toContinuousLinearMap).comp D.symm.toContinuousLinearMap) := by
    ext z
    simp
  rw [h, norm_sub_rev A.toContinuousLinearMap]
  apply (A.symm.toContinuousLinearMap.opNorm_comp_le _).trans
  refine mul_le_mul ha ?_ (norm_nonneg _) ((norm_nonneg _).trans ha)
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  exact mul_le_mul_of_nonneg_left hd (norm_nonneg _)

/-- The conjugation action is Lipschitz on each uniformly bounded set
whose inverses are uniformly bounded. -/
theorem norm_Ad_sub_le (A D : E ≃L[ℝ] E) {K : ℝ}
    (ha : ‖A.symm.toContinuousLinearMap‖ ≤ K)
    (hd : ‖D.symm.toContinuousLinearMap‖ ≤ K)
    (hf : ‖D.toContinuousLinearMap‖ ≤ K) (Z : E →L[ℝ] E) :
    ‖Ad A Z - Ad D Z‖ ≤
      (K + K ^ 3) * ‖A.toContinuousLinearMap - D.toContinuousLinearMap‖ * ‖Z‖ := by
  let T := A.toContinuousLinearMap - D.toContinuousLinearMap
  let S := A.symm.toContinuousLinearMap - D.symm.toContinuousLinearMap
  have h : Ad A Z - Ad D Z = T.comp (Z.comp A.symm.toContinuousLinearMap) +
      D.toContinuousLinearMap.comp (Z.comp S) := by
    ext z
    simp [T, S, Ad]
  have hK := (norm_nonneg _).trans ha
  have h₁ : ‖T.comp (Z.comp A.symm.toContinuousLinearMap)‖ ≤ ‖T‖ * (‖Z‖ * K) := by
    apply (T.opNorm_comp_le _).trans
    exact mul_le_mul_of_nonneg_left ((Z.opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_left ha (norm_nonneg _))) (norm_nonneg _)
  have h₂ : ‖D.toContinuousLinearMap.comp (Z.comp S)‖ ≤
      K * (‖Z‖ * (K * (‖T‖ * K))) := by
    apply (D.toContinuousLinearMap.opNorm_comp_le _).trans
    refine mul_le_mul hf ?_ (norm_nonneg _) hK
    exact (Z.opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_left (norm_inverse_sub_le A D ha hd) (norm_nonneg _))
  rw [h]
  apply ((norm_add_le _ _).trans (add_le_add h₁ h₂)).trans
  unfold T
  exact le_of_eq (by ring)

namespace Cocycle

variable {M : Type} [MetricSpace M] {g : M → M} (C : Cocycle g E)

/-- Isometric comparisons of endomorphism fibers in local frames. The
frame selected by the label at `x` is used to express data at `y` in the
reference coordinates at `x`. -/
structure HolderFrames where
  α : ℝ
  hα : 0 < α
  L : ℝ
  hL : 0 < L
  δ : ℝ
  hδ : 0 < δ
  label : M → ℕ
  measurable : @Measurable M ℕ (borel M) _ label
  I : ℕ → M → (E →L[ℝ] E) ≃ₗᵢ[ℝ] (E →L[ℝ] E)
  control : ∀ x y, dist x y < δ → ∀ Z,
    ‖I (label (g x)) (g y) (Ad (C.step y) Z) - Ad (C.step x) (I (label x) y Z)‖ ≤
      L * dist x y ^ α * ‖Z‖

namespace HolderFrames

/-- Express a step in source and target coordinates prescribed by two
possibly different isometries. -/
def reframe (P Q : E ≃ₗᵢ[ℝ] E) (A : E ≃L[ℝ] E) : E ≃L[ℝ] E :=
  (P.symm.toContinuousLinearEquiv.trans A).trans Q.toContinuousLinearEquiv

private theorem reframe_norm_le (P Q : E ≃ₗᵢ[ℝ] E) (A : E ≃L[ℝ] E) :
    ‖(reframe P Q A).toContinuousLinearMap‖ ≤ ‖A.toContinuousLinearMap‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro z
  change ‖Q (A.toContinuousLinearMap (P.symm z))‖ ≤ _
  rw [Q.norm_map, ← P.symm.norm_map z]
  exact A.toContinuousLinearMap.le_opNorm _

private theorem conjugate_norm_le (P : E ≃ₗᵢ[ℝ] E) (Z : E →L[ℝ] E) :
    ‖Ad P.toContinuousLinearEquiv Z‖ ≤ ‖Z‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro z
  change ‖P (Z (P.symm z))‖ ≤ _
  rw [P.norm_map]
  simpa using Z.le_opNorm (P.symm z)

/-- Isometric changes of coordinates on the underlying space induce
isometric changes of coordinates on its endomorphisms. -/
def conjugate (P : E ≃ₗᵢ[ℝ] E) : (E →L[ℝ] E) ≃ₗᵢ[ℝ] (E →L[ℝ] E) where
  toFun := Ad P.toContinuousLinearEquiv
  invFun := Ad P.symm.toContinuousLinearEquiv
  left_inv Z := by ext z; simp [Ad]
  right_inv Z := by ext z; simp [Ad]
  map_add' Z W := by ext z; simp [Ad]
  map_smul' a Z := by ext z; simp [Ad]
  norm_map' Z := by
    apply le_antisymm (conjugate_norm_le P Z)
    have h := conjugate_norm_le P.symm (Ad P.toContinuousLinearEquiv Z)
    have hid : Ad P.symm.toContinuousLinearEquiv (Ad P.toContinuousLinearEquiv Z) = Z := by
      ext z
      simp [Ad]
    rwa [hid] at h

theorem conjugate_Ad (P Q : E ≃ₗᵢ[ℝ] E) (A : E ≃L[ℝ] E) (Z : E →L[ℝ] E) :
    conjugate Q (Ad A Z) = Ad (reframe P Q A) (conjugate P Z) := by
  ext z
  simp [conjugate, reframe, Ad]

/-- Local isometric trivializations suffice. At a reference point the
comparison step is written in the charts selected at both ends of the
reference step. Hölder control of those forward maps implies the full
comparison estimate on endomorphisms. -/
noncomputable def of_local {α L δ K : ℝ} (hα : 0 < α) (hL : 0 < L) (hδ : 0 < δ)
    (hK : 0 < K) (hF : ∀ x, ‖(C.step x).toContinuousLinearMap‖ ≤ K)
    (hI : ∀ x, ‖(C.step x).symm.toContinuousLinearMap‖ ≤ K)
    (label : M → ℕ) (hm : @Measurable M ℕ (borel M) _ label)
    (J : ℕ → M → E ≃ₗᵢ[ℝ] E)
    (h : ∀ x y, dist x y < δ →
      ‖(reframe (J (label x) y) (J (label (g x)) (g y)) (C.step y)).toContinuousLinearMap -
        (C.step x).toContinuousLinearMap‖ ≤ L * dist x y ^ α) : C.HolderFrames where
  α := α
  hα := hα
  L := (K + K ^ 3) * L
  hL := by positivity
  δ := δ
  hδ := hδ
  label := label
  measurable := hm
  I := fun i x => conjugate (J i x)
  control x y hd Z := by
    let P := J (label x) y
    let Q := J (label (g x)) (g y)
    have hi : ‖(reframe P Q (C.step y)).symm.toContinuousLinearMap‖ ≤ K :=
      (reframe_norm_le Q P (C.step y).symm).trans (hI y)
    rw [conjugate_Ad P Q]
    apply (norm_Ad_sub_le _ _ hi (hI x) (hF x) _).trans
    rw [(conjugate P).norm_map, mul_assoc (K + K ^ 3) L]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h x y hd) (by positivity))
      (norm_nonneg _)

/-- Global coordinates are a special case. Only the forward steps need a
Hölder estimate, since the inverse norms are uniformly bounded. -/
noncomputable def of_step {α L δ K : ℝ} (hα : 0 < α) (hL : 0 < L) (hδ : 0 < δ)
    (hK : 0 < K) (hF : ∀ x, ‖(C.step x).toContinuousLinearMap‖ ≤ K)
    (hI : ∀ x, ‖(C.step x).symm.toContinuousLinearMap‖ ≤ K)
    (h : ∀ x y, dist x y < δ →
      ‖(C.step y).toContinuousLinearMap - (C.step x).toContinuousLinearMap‖ ≤
        L * dist x y ^ α) : C.HolderFrames :=
  of_local C hα hL hδ hK hF hI (fun _ => 0) measurable_const
    (fun _ _ => LinearIsometryEquiv.refl ℝ E) h

variable {C}

/-- A growing norm comparison at the next point is compensated by
exponential tracking at the current point. Advancing the index costs
at most one extra factor of `q`. -/
theorem shadow_bound (H : C.HolderFrames) {q τ B η b : ℝ} {i n : ℕ} {x y : M}
    (hq : 1 < q) (hqτ : q * τ ^ H.α ≤ 1) (hτ : 0 ≤ τ) (hB : 1 ≤ B)
    (hη : 0 < η) (hηδ : η < H.δ) (hi : i < n)
    (hb : 0 ≤ b) (hb' : b ≤ B * q ^ min (i + 1) (n - (i + 1)))
    (hd : dist x y ≤ η * τ ^ min i (n - i)) (Z : E →L[ℝ] E) :
    b * ‖H.I (H.label (g x)) (g y) (Ad (C.step y) Z) -
        Ad (C.step x) (H.I (H.label x) y Z)‖ ≤ B * q * H.L * η ^ H.α * ‖Z‖ := by
  have hq' := zero_lt_one.trans hq
  have hB' := zero_lt_one.trans_le hB
  have hτ' : τ ≤ 1 := by
    by_contra! ht
    exact hq.not_ge ((le_mul_of_one_le_right hq'.le (Real.one_le_rpow ht.le H.hα.le)).trans hqτ)
  have hnear : dist x y < H.δ :=
    (hd.trans (mul_le_of_le_one_right hη.le (pow_le_one₀ hτ hτ'))).trans_lt hηδ
  let m := min i (n - i)
  have hindex : min (i + 1) (n - (i + 1)) ≤ m + 1 := by
    unfold m
    omega
  have hw := hb'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq.le hindex) hB'.le)
  have hdist : dist x y ^ H.α ≤ η ^ H.α * (τ ^ H.α) ^ m := by
    apply (Real.rpow_le_rpow dist_nonneg hd H.hα.le).trans
    rw [Real.mul_rpow hη.le (pow_nonneg hτ _), ← Real.rpow_natCast_mul hτ,
      mul_comm _ H.α, Real.rpow_mul_natCast hτ]
  have hcomp : b * dist x y ^ H.α ≤ B * q * η ^ H.α := by
    apply (mul_le_mul hw hdist (Real.rpow_nonneg dist_nonneg _) (by positivity)).trans
    calc
      _ = B * q * η ^ H.α * (q * τ ^ H.α) ^ m := by rw [pow_succ, mul_pow]; ring
      _ ≤ B * q * η ^ H.α := mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (by positivity) hqτ)
  apply (mul_le_mul_of_nonneg_left (H.control x y hnear Z) hb).trans
  calc
    _ = b * dist x y ^ H.α * H.L * ‖Z‖ := by ring
    _ ≤ B * q * η ^ H.α * H.L * ‖Z‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcomp H.hL.le) (norm_nonneg _)
    _ = _ := by ring

end HolderFrames

end Cocycle

end OneSided
