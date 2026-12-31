module

public import OneSided.HolonomyLimit
public import OneSided.ChartVolume

/-!
# Uniform continuity of absolute Jacobians near linear isometries
-/

@[expose] public section
noncomputable section
open Function Filter Set Topology
open scoped ContDiff
namespace OneSided.UnstableRegular

open Metric LinearSpeed

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]

lemma isometry_det (I : E ≃ₗᵢ[ℝ] E) :
    |(I : E →L[ℝ] E).det| = 1 := by
  have hu (J : E ≃ₗᵢ[ℝ] E) : |LinearMap.det J.toLinearEquiv.toLinearMap| ≤ 1 := by
    have h := det_bound J.toContinuousLinearEquiv
    have he : upper J.toContinuousLinearEquiv = 1 := J.norm_toContinuousLinearMap
    rw [he,one_pow] at h
    exact h
  have h := hu I.symm
  change |LinearMap.det (I.toLinearEquiv.symm : E →ₗ[ℝ] E)| ≤ 1 at h
  rw [LinearEquiv.det_coe_symm,abs_inv] at h
  have hp := abs_pos.mpr I.toLinearEquiv.isUnit_det'.ne_zero
  exact le_antisymm (hu I) ((inv_le_one₀ hp).mp h)

theorem jacobian_near (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (I : E ≃ₗᵢ[ℝ] E) (T : E →L[ℝ] E),
      dist (I : E →L[ℝ] E) T ≤ δ → ‖T‖ ≤ 2 → dist |T.det| 1 < ε := by
  have h := (isCompact_closedBall (0 : E →L[ℝ] E) 2).uniformContinuousOn_of_continuous
    (ContinuousLinearMap.continuous_det.abs.continuousOn)
  obtain ⟨r,hr,hb⟩ := uniformContinuousOn_iff.mp h ε he
  refine ⟨min 1 (r/2),lt_min one_pos (half_pos hr),min_le_left _ _,fun I T ht hT => ?_⟩
  have hi : (I : E →L[ℝ] E) ∈ closedBall 0 2 := by
    rw [mem_closedBall,dist_zero_right,I.norm_toContinuousLinearMap]; norm_num
  have hs : T ∈ closedBall 0 2 := by rwa [mem_closedBall,dist_zero_right]
  rw [← isometry_det I]
  exact hb _ hs _ hi ((dist_comm T _).trans_lt <|
    ht.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr)))

end OneSided.UnstableRegular
