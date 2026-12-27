module

public import OneSided.Conjugation
public import OneSided.Comparison
public import Mathlib.Topology.MetricSpace.Holder

/-!
# A Hölder generator in a fixed frame

A single Hölder estimate on the forward generator yields the measurable
steps and the frame comparison on endomorphisms. The quotient of the
continuous one-step distortion by the forward norm gives continuity of
the inverse norm. Compactness and the resolvent estimate then give
continuity of the inverse generator, even for incomplete model spaces.
-/

@[expose] public section

open Set Filter Topology
open scoped NNReal

namespace OneSided.Cocycle

variable {M E : Type} [MetricSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : M → M} {C : Cocycle g E}

/-- All steps use the same global coordinates. The estimate need only
hold at distances below a fixed positive radius. -/
def GlobalHolder (C : Cocycle g E) : Prop :=
  ∃ α L δ : ℝ, 0 < α ∧ 0 < L ∧ 0 < δ ∧ ∀ x y, dist x y < δ →
    ‖(C.step y).toContinuousLinearMap - (C.step x).toContinuousLinearMap‖ ≤
      L * dist x y ^ α

namespace GlobalHolder

/-- Formulation with real constants and an estimate for every pair. -/
theorem of_bound {α L : ℝ} (hα : 0 < α)
    (h : ∀ x y, ‖(C.step x).toContinuousLinearMap - (C.step y).toContinuousLinearMap‖ ≤
      L * dist x y ^ α) : C.GlobalHolder := by
  refine ⟨α, max 1 L, 1, hα, lt_of_lt_of_le zero_lt_one (le_max_left _ _), zero_lt_one,
    fun x y _ => ?_⟩
  rw [norm_sub_rev]
  exact (h x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- Mathlib's global Hölder condition also covers a constant generator. -/
theorem of_holderWith {α L : ℝ≥0} (hα : 0 < α)
    (h : HolderWith L α (fun x => (C.step x).toContinuousLinearMap)) : C.GlobalHolder := by
  apply of_bound (L := (L : ℝ)) (α := (α : ℝ)) (by exact_mod_cast hα)
  intro x y
  rw [← dist_eq_norm]
  exact h.dist_le x y

theorem continuous (h : C.GlobalHolder) :
    Continuous (fun x => (C.step x).toContinuousLinearMap) := by
  obtain ⟨α,L,δ,hα,_,hδ,h⟩ := h
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hd : Tendsto (fun y => dist y x) (𝓝 x) (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp tendsto_id
  have hlim : Tendsto (fun y => L * dist y x ^ α) (𝓝 x) (𝓝 0) := by
    simpa only [mul_zero] using (hd.rpow_const_nhds_zero hα).const_mul L
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun y => dist_nonneg) ?_
  filter_upwards [hd.eventually (gt_mem_nhds hδ)] with y hy
  rw [dist_eq_norm, norm_sub_rev]
  exact h y x hy

/-- Scalar continuity of the one-step distortion suffices for the
inverse norm. No continuity of inversion is assumed. -/
theorem continuous_inverse_norm (h : C.GlobalHolder) :
    Continuous (fun x => ‖(C.step x).symm.toContinuousLinearMap‖) := by
  cases subsingleton_or_nontrivial E with
  | inl ht =>
    have hz (x : M) : (C.step x).symm.toContinuousLinearMap = 0 := by
      ext y
      exact Subsingleton.elim _ _
    simp only [hz, norm_zero]
    exact continuous_const
  | inr ht =>
    have hone (x : M) : segment g C.step 1 x = C.step x := by
      ext y
      rfl
    have hdist : Continuous (fun x => distortion (C.step x)) := by
      simpa only [hone] using C.regular 1
    have hn (x : M) : ‖(C.step x).toContinuousLinearMap‖ ≠ 0 := by
      intro hx
      have hl := distortion_ge_one (C.step x)
      rw [distortion, hx, zero_mul] at hl
      exact not_le_of_gt zero_lt_one hl
    have heq (x : M) : distortion (C.step x) / ‖(C.step x).toContinuousLinearMap‖ =
        ‖(C.step x).symm.toContinuousLinearMap‖ := mul_div_cancel_left₀ _ (hn x)
    simpa only [Pi.div_def, heq] using hdist.div h.continuous.norm hn

variable [CompactSpace M]

/-- A common positive bound for both generators. -/
theorem bounds (h : C.GlobalHolder) :
    ∃ K : ℝ, 0 < K ∧ (∀ x, ‖(C.step x).toContinuousLinearMap‖ ≤ K) ∧
      ∀ x, ‖(C.step x).symm.toContinuousLinearMap‖ ≤ K := by
  obtain ⟨B,hB⟩ := (isCompact_range h.continuous.norm).bddAbove
  obtain ⟨D,hD⟩ := (isCompact_range h.continuous_inverse_norm).bddAbove
  refine ⟨max 1 (max B D), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_, ?_⟩
  · exact fun x => (hB (mem_range_self x)).trans
      ((le_max_left B D).trans (le_max_right _ _))
  · exact fun x => (hD (mem_range_self x)).trans
      ((le_max_right B D).trans (le_max_right _ _))

theorem continuous_inverse (h : C.GlobalHolder) :
    Continuous (fun x => (C.step x).symm.toContinuousLinearMap) := by
  obtain ⟨K,_,_,hi⟩ := h.bounds
  apply continuous_iff_continuousAt.mpr
  intro x
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hl := tendsto_iff_dist_tendsto_zero.mp (h.continuous.tendsto x)
  have hu := (hl.mul_const K).const_mul K
  rw [zero_mul, mul_zero] at hu
  refine squeeze_zero (fun _ => dist_nonneg) (fun y => ?_) hu
  simp only [dist_eq_norm]
  exact norm_inverse_sub_le _ _ (hi y) (hi x)

/-- Measurable forward and inverse steps in the fixed coordinates. -/
theorem measurableSteps (h : C.GlobalHolder) : C.MeasurableSteps := by
  let := borel M
  let : BorelSpace M := ⟨rfl⟩
  exact ⟨h.continuous.measurable, h.continuous_inverse.measurable⟩

/-- The global frame gives a local comparison system with constant label. -/
noncomputable def frames (h : C.GlobalHolder) : C.HolderFrames :=
  let data := h.choose_spec.choose_spec.choose_spec
  let estimates := h.bounds.choose_spec
  HolderFrames.of_step C data.1 data.2.1 data.2.2.1 estimates.1
    estimates.2.1 estimates.2.2 data.2.2.2

theorem frames_label (h : C.GlobalHolder) (x : M) : h.frames.label x = 0 := rfl

theorem nonempty_frames (h : C.GlobalHolder) : Nonempty C.HolderFrames :=
  ⟨h.frames⟩

end GlobalHolder
end OneSided.Cocycle
