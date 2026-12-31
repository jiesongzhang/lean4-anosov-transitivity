module

public import OneSided.SpectrumBridgeLinear
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Jacobian and slow translation in exponential coordinates

The Jacobian of every iterate follows from additive Haar measure in
exponential coordinates. For the length estimate, compatibility of the
exponential chart with integer powers suffices. No smoothness or
Lipschitz bound for the exponential chart is needed.
-/

@[expose] public section

open Function MeasureTheory Filter Metric Set Real Topology
open scoped ENNReal
namespace OneSided.SpectrumBridge

variable {S : Type*} [Group S] [MetricSpace S] [MeasurableSpace S] {d : ℕ}

/-- Coordinates on the model stable group, with its stable spectrum
specified by the roots of the characteristic polynomial. -/
structure LogChart (L : S ≃* S) (μ : Measure S) (σ : Fin d → ℂ) where
  A : RealAction d
  roots : A.Roots σ
  Exp : (Fin d → ℝ) ≃ₜ S
  powers : ∀ (k : ℕ) v, Exp ((k : ℝ) • v) = (Exp v)^k
  linearizes : Semiconj Exp A L
  vol : Measure (Fin d → ℝ)
  [haar : vol.IsAddHaarMeasure]
  volume : vol.map Exp = μ

namespace LogChart

variable {L : S ≃* S} {μ : Measure S} {σ : Fin d → ℂ} (J : LogChart L μ σ)

include J in
theorem continuous : Continuous L := by
  have he : (⇑L) = J.Exp ∘ J.A ∘ J.Exp.symm := by
    ext v
    simp only [comp_apply,J.linearizes _,J.Exp.apply_symm_apply]
  rw [he]
  exact J.Exp.continuous.comp (J.A.continuous.comp J.Exp.symm.continuous)

theorem inverse (n : ℕ) (v : Fin d → ℝ) :
    L.symm^[n] (J.Exp v) = J.Exp (J.A.symm^[n] v) := by
  have h : Semiconj J.Exp J.A.symm L.symm := by
    intro x
    apply L.injective
    rw [L.apply_symm_apply,← J.linearizes,J.A.apply_symm_apply]
  exact (h.iterate_right n v).symm

variable [BorelSpace S]

include J in
/-- The full determinant on the real stable space comes from *all*
the complex roots, with algebraic multiplicity. -/
theorem preimage (s : Set S) (hs : MeasurableSet s) :
    μ (L ⁻¹' s) = ENNReal.ofReal (∏ i, ‖σ i‖)⁻¹ * μ s := by
  let _ := J.haar
  have he : J.Exp ⁻¹' (L ⁻¹' s) = J.A.symm '' (J.Exp ⁻¹' s) := by
    ext v
    constructor
    · intro h
      exact ⟨J.A v,show J.Exp (J.A v) ∈ s from by rw [J.linearizes]; exact h,
        J.A.symm_apply_apply v⟩
    · rintro ⟨w,hw,rfl⟩
      change L (J.Exp (J.A.symm w)) ∈ s
      rwa [← J.linearizes,J.A.apply_symm_apply]
  rw [← J.volume, Measure.map_apply J.Exp.measurable (J.continuous.measurable hs),
    Measure.map_apply J.Exp.measurable hs, he, J.vol.addHaar_image_continuousLinearEquiv,
    show LinearMap.det (J.A.symm : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) =
      (LinearMap.det (J.A : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)))⁻¹ from
        LinearEquiv.det_coe_symm J.A.toLinearEquiv,abs_inv,J.A.det_eq J.roots]

include J in
theorem jacobian (hσ : ∀ i, 0 < ‖σ i‖) (s : Set S) (hs : MeasurableSet s) (n : ℕ) :
    μ.real (L^[n] ⁻¹' s) =
      exp ((∑ i, log ‖σ i‖⁻¹) * n) * μ.real s := by
  have hp : 0 < ∏ i, ‖σ i‖ := Finset.prod_pos (fun i _ => hσ i)
  have hsum : exp (∑ i, log ‖σ i‖⁻¹) = (∏ i, ‖σ i‖)⁻¹ := by
    simp_rw [log_inv]
    rw [Finset.sum_neg_distrib,← log_prod (fun i _ => (hσ i).ne'),exp_neg,exp_log hp]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ,preimage_comp]
    have hm := J.preimage _ (J.continuous.measurable.iterate n hs)
    rw [Measure.real,hm,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
    rw [← measureReal_def, ih, Nat.cast_succ,mul_add,mul_one,exp_add,hsum]
    ring

omit [BorelSpace S] [MeasurableSpace S] in
private theorem dist_pow [IsIsometricSMul S S] (x : S) (n : ℕ) :
    dist 1 (x^n) ≤ (n : ℝ) * dist 1 x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    apply (dist_triangle _ (x^n) _).trans
    exact add_le_add ih (by simpa only [mul_one] using (dist_mul_left (x^n) 1 x).le)

omit [BorelSpace S] in
/-- A compact unit ball and the power law give a global affine
upper bound, for any compatible left-invariant metric. -/
theorem distance [IsIsometricSMul S S] :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v, dist 1 (J.Exp v) ≤ B * (1 + ‖v‖) := by
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0 : Fin d → ℝ) 1).exists_bound_of_continuousOn
    (continuous_const.dist J.Exp.continuous).continuousOn (f := fun v => dist (1 : S) (J.Exp v))
  let B := max 0 D
  have hB : 0 ≤ B := le_max_left _ _
  refine ⟨B,hB,fun v => ?_⟩
  by_cases hv : v = 0
  · have he : J.Exp 0 = 1 := by simpa only [Nat.cast_zero,zero_smul,pow_zero] using J.powers 0 v
    rw [hv,he,dist_self]
    positivity
  let k := ⌈‖v‖⌉₊
  have hk : ‖v‖ ≤ (k : ℝ) := Nat.le_ceil _
  have hk' : 0 < (k : ℝ) := (norm_pos_iff.mpr hv).trans_le hk
  let w := (k : ℝ)⁻¹ • v
  have hw : w ∈ closedBall (0 : Fin d → ℝ) 1 := by
    rw [mem_closedBall,dist_zero_right]
    unfold w
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hk',mul_one]
    exact hk
  have hb := hD w hw
  rw [Real.norm_of_nonneg dist_nonneg] at hb
  have he : J.Exp v = (J.Exp w)^k := by rw [← J.powers,smul_inv_smul₀ hk'.ne']
  rw [he,mul_comm B,add_comm 1]
  exact (dist_pow _ k).trans (mul_le_mul (Nat.ceil_lt_add_one (norm_nonneg v)).le
    (hb.trans (le_max_right _ _)) dist_nonneg (by positivity))

omit [BorelSpace S] in
private theorem far [ProperSpace S] (R : ℝ) {v : Fin d → ℝ} (hv : v ≠ 0) :
    ∃ t : ℝ, 2 * R < dist 1 (J.Exp (t • v)) := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall (1 : S) (2 * R)).exists_bound_of_continuousOn
    J.Exp.symm.continuous.continuousOn
  let t := (|B| + 1) / ‖v‖
  have hn := norm_pos_iff.mpr hv
  have ht : 0 ≤ t := by unfold t; positivity
  refine ⟨t,lt_of_not_ge fun h => ?_⟩
  have hb := hB (J.Exp (t • v)) (mem_closedBall.mpr ((dist_comm _ _).trans_le h))
  rw [J.Exp.symm_apply_apply,norm_smul,Real.norm_of_nonneg ht,show t * ‖v‖ = |B| + 1
    from div_mul_cancel₀ _ hn.ne'] at hb
  exact (lt_add_one _).not_ge (hb.trans (le_abs_self _))

include J in
omit [BorelSpace S] in
/-- A separating translation for *each* stable eigenvalue. -/
theorem slow [ProperSpace S] [IsIsometricSMul S S] (j : Fin d)
    (hj : 0 < ‖σ j‖) (hj' : ‖σ j‖ < 1) (R : ℝ) :
    ∃ w : S, 2 * R < dist 1 w ∧ ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
      dist 1 (L.symm^[n] w) ≤ exp ((log ‖σ j‖⁻¹ + δ) * n) := by
  obtain ⟨v,C,hv,hC,hbound⟩ := J.A.slow_direction J.roots j hj
  obtain ⟨t,ht⟩ := J.far R hv
  obtain ⟨B,hB,hb⟩ := J.distance
  refine ⟨J.Exp (t • v),ht,fun δ hδ => ?_⟩
  let D := B * (1 + ‖t‖ * C)
  obtain ⟨N,hN⟩ := exists_nat_gt (D / δ)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hD : D ≤ exp (δ * n) := by
    have he := ((div_lt_iff₀ hδ).mp hN).le.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hδ.le)
    exact (he.trans (by rw [mul_comm]; exact (lt_add_one _).le)).trans (add_one_le_exp _)
  have hvn : J.A.symm^[n] (t • v) = t • J.A.symm^[n] v := by
    clear hn hD
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply',iterate_succ_apply',ih,map_smul]
  have hp : 1 ≤ ‖σ j‖⁻¹ ^ n := one_le_pow₀ (one_le_inv₀ hj |>.mpr hj'.le)
  rw [J.inverse,hvn,add_mul,exp_add,mul_comm (log _),exp_nat_mul,exp_log (inv_pos.mpr hj)]
  apply (hb _).trans
  rw [norm_smul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hD (by positivity))
  apply (mul_le_mul_of_nonneg_left (add_le_add hp
    (mul_le_mul_of_nonneg_left (hbound n) (norm_nonneg t))) hB).trans_eq
  unfold D
  ring

end LogChart
end OneSided.SpectrumBridge
