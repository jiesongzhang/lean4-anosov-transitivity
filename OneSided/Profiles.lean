module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Measurable pairs of homogeneous profiles

Restriction to the closed unit ball turns two continuous homogeneous
functions on a finite-dimensional normed space into a single point of a
second-countable metric space. The distance there controls both differences
uniformly in direction. Pointwise measurability suffices.
-/

@[expose] public section

namespace OneSided

/-- The sup metric on the unit ball, with the maximum metric on pairs. -/
abbrev ProfilePair (X : Type) [NormedAddCommGroup X] :=
  C(Metric.closedBall (0 : X) 1, ℝ × ℝ)

variable {M X : Type} [MeasurableSpace M] [NormedAddCommGroup X]
  [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- A common measurable marker for the two profiles. At nearby marker
values the errors in both heights are small relative to each vector's norm. -/
theorem profile_pair (u v : M → X → ℝ)
    (hu : ∀ z, Measurable (fun x => u x z)) (huc : ∀ x, Continuous (u x))
    (huh : ∀ x z (a : ℝ), 0 ≤ a → u x (a • z) = a * u x z)
    (hv : ∀ z, Measurable (fun x => v x z)) (hvc : ∀ x, Continuous (v x))
    (hvh : ∀ x z (a : ℝ), 0 ≤ a → v x (a • z) = a * v x z) :
    ∃ φ : M → ProfilePair X, Measurable φ ∧ ∀ x y z,
      |u x z - u y z| ≤ dist (φ x) (φ y) * ‖z‖ ∧
      |v x z - v y z| ≤ dist (φ x) (φ y) * ‖z‖ := by
  let φ : M → ProfilePair X := fun x =>
    ⟨fun z => (u x z, v x z), ((huc x).prodMk (hvc x)).comp continuous_subtype_val⟩
  refine ⟨φ, ContinuousMap.measurable_iff_eval.mpr (fun z => (hu z).prodMk (hv z)), ?_⟩
  intro x y z
  have hz : ‖z‖⁻¹ • z ∈ Metric.closedBall (0 : X) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases h : z = 0
    · simp [h]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
  let w : Metric.closedBall (0 : X) 1 := ⟨_, hz⟩
  have hw : ‖z‖ • (w : X) = z := by
    change ‖z‖ • ‖z‖⁻¹ • z = z
    by_cases h : z = 0 <;> simp [h]
  have hdist := ContinuousMap.dist_apply_le_dist (f := φ x) (g := φ y) w
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hdist
  have hscale (f : M → X → ℝ) (hf : ∀ x z (a : ℝ), 0 ≤ a → f x (a • z) = a * f x z)
      (hl : |f x w - f y w| ≤ dist (φ x) (φ y)) :
      |f x z - f y z| ≤ dist (φ x) (φ y) * ‖z‖ := by
    have hx := hf x w ‖z‖ (norm_nonneg _)
    have hy := hf y w ‖z‖ (norm_nonneg _)
    rw [hw] at hx hy
    rw [hx, hy, ← mul_sub, abs_mul, abs_of_nonneg (norm_nonneg z), mul_comm]
    exact mul_le_mul_of_nonneg_right hl (norm_nonneg _)
  exact ⟨hscale u huh (max_le_iff.mp hdist).1, hscale v hvh (max_le_iff.mp hdist).2⟩

end OneSided
