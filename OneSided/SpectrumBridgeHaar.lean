module

public import OneSided.SpectrumBridgeModel
public import Mathlib.MeasureTheory.Group.ModularCharacter

/-!
# Unimodularity from a contracting automorphism

The comparison on the stable group uses right translations although its
metric and its Haar measure are left invariant. A contracting automorphism
suffices: the modular character is invariant along each automorphism
orbit, and on the unit ball it is bounded by a ratio of two ball volumes.
-/

@[expose] public section

open MeasureTheory Filter Metric Set Topology
open scoped NNReal ENNReal
namespace OneSided.SpectrumBridge

variable {S : Type*} [Group S] [MetricSpace S] [ProperSpace S] [IsTopologicalGroup S]
    [MeasurableSpace S] [BorelSpace S] (μ : Measure S) [μ.IsHaarMeasure]

/-- The multiplicative factor for right translation of arbitrary
measurable regions. -/
theorem right_factor (g : S) {s : Set S} (hs : MeasurableSet s) :
    μ.real ((· * g) ⁻¹' s) = (Measure.modularCharacter g : ℝ) * μ.real s := by
  rw [← map_measureReal_apply (measurable_mul_const g) hs,
    Measure.map_right_mul_eq_modularCharacterFun_smul,measureReal_nnreal_smul_apply]
  rfl

variable [IsIsometricSMul S S]

/-- If every orbit enters the unit ball and the automorphism scales
volume by a constant, left Haar measure is also right invariant. -/
theorem right_invariant (L : S ≃* S) (hL : Measurable L) {c : ℝ} (hc : 0 < c)
    (hvol : ∀ s, MeasurableSet s → μ.real (L ⁻¹' s) = c * μ.real s)
    (hsmall : ∀ x : S, ∃ n : ℕ, L^[n] x ∈ ball 1 1) : μ.IsMulRightInvariant := by
  let D : S → ℝ := fun g => Measure.modularCharacter g
  let B := ball (1 : S) 1
  have hm : MeasurableSet B := measurableSet_ball
  have hb : 0 < μ.real B := ENNReal.toReal_pos (measure_ball_pos μ _ zero_lt_one).ne'
    measure_ball_ne_top
  have hi (g : S) : D (L g) = D g := by
    have he : L ⁻¹' ((· * L g) ⁻¹' B) = (· * g) ⁻¹' (L ⁻¹' B) := by
      ext x
      simp only [mem_preimage,map_mul]
    have h := congrArg μ.real he
    rw [hvol _ (measurable_mul_const _ hm),right_factor μ _ hm,right_factor μ _ (hL hm),
      hvol _ hm,mul_left_comm] at h
    exact mul_right_cancel₀ (mul_pos hc hb).ne' h
  have bound (g : S) : D g ≤ μ.real (ball 1 2) / μ.real B := by
    obtain ⟨n,hn⟩ := hsmall g
    have he (k : ℕ) : D (L^[k] g) = D g := by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply',hi,ih]
    rw [← he n,le_div_iff₀ hb]
    apply (right_factor μ (L^[n] g) hm).symm.le.trans
    apply measureReal_mono _ measure_ball_ne_top
    intro x hx
    have hd : dist x (x * L^[n] g) = dist (L^[n] g) 1 := by
      rw [dist_comm]
      simpa only [mul_one] using dist_mul_left x (L^[n] g) 1
    exact mem_ball.mpr ((dist_triangle _ (x * L^[n] g) _).trans_lt
      (by linarith only [hd,mem_ball.mp hn,mem_ball.mp (show x * L^[n] g ∈ B from hx)]))
  have hu (g : S) : D g ≤ 1 := by
    by_contra! h
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (μ.real (ball 1 2) / μ.real B) h
    have he : D (g^n) = (D g)^n := by unfold D; rw [map_pow,NNReal.coe_pow]
    exact hn.not_ge (he ▸ bound (g^n))
  constructor
  intro g
  have he : D g = 1 := by
    apply le_antisymm (hu g)
    have hm' : D g * D g⁻¹ = 1 := by
      unfold D
      rw [← NNReal.coe_mul,← map_mul,mul_inv_cancel,map_one,NNReal.coe_one]
    exact hm'.symm.le.trans (mul_le_of_le_one_right (NNReal.coe_nonneg _) (hu g⁻¹))
  have he' : Measure.modularCharacterFun g = 1 := NNReal.eq he
  rw [Measure.map_right_mul_eq_modularCharacterFun_smul,he',one_smul]

namespace LogChart
variable {μ} {L : S ≃* S} {d : ℕ} {σ : Fin d → ℂ} (J : LogChart L μ σ)

include J in
theorem right_haar (hL : ∀ g : S, Tendsto (fun n : ℕ => L^[n] g) atTop (𝓝 1))
    (hσ : ∀ i, 0 < ‖σ i‖) : μ.IsMulRightInvariant := by
  refine right_invariant μ L J.continuous.measurable
    (Real.exp_pos (∑ i, Real.log ‖σ i‖⁻¹)) (fun s hs => ?_) (fun x => ?_)
  · simpa using J.jacobian hσ s hs 1
  · exact ((hL x).eventually (ball_mem_nhds _ zero_lt_one)).exists

end LogChart
end OneSided.SpectrumBridge
