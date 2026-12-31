module

public import OneSided.Radial
public import OneSided.ModelSpectrum

/-!
# From weak Poincaré to a bounded displacement of local averages

We work first on the original leaf. Subdivision only uses minimizing
segments. There is no global Poincaré inequality on that leaf. The same
subdivision on the model group gives exactly the number of unit steps
used in the upper integral estimate.
-/

@[expose] public section

open Metric MeasureTheory Set Real
open scoped ENNReal

namespace OneSided

variable {W S : Type*} [MetricSpace W] [MetricSpace S]

/-- Traverse a segment in steps of at most `r`, padding it once the
endpoint is reached. All intermediate points stay near the endpoint. -/
theorem HasSegments.subdivide_to (h : HasSegments W) (x y : W)
    {r : ℝ} (hr : 0 < r) {N : ℕ} (hN : dist y x ≤ (N : ℝ) * r) :
    ∃ c : ℕ → W, c 0 = y ∧ c N = x ∧
      (∀ i, dist (c i) (c (i+1)) ≤ r) ∧ (∀ i, dist (c i) x ≤ dist y x) := by
  obtain ⟨γ,hγ⟩ := h.radial x y
  refine ⟨fun i => γ (i * r), ?_, hγ.stop hN, ?_, ?_⟩
  · simpa only [Nat.cast_zero, zero_mul] using hγ.start
  · intro i
    dsimp only
    rw [dist_comm, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm _ r]
    exact (hγ.step (le_add_of_nonneg_left hr.le)).trans_eq (add_sub_cancel_right _ _)
  · intro i
    rw [hγ.radius _ (by positivity)]
    exact max_le (sub_le_self _ (by positivity)) dist_nonneg

theorem HasSegments.unit_steps (h : HasSegments S) (x y : S) :
    ∃ (m : ℕ) (c : ℕ → S), c 0 = x ∧ c m = y ∧
      (∀ i < m, dist (c i) (c (i+1)) ≤ 1) ∧ (m : ℝ) ≤ 1 + dist x y := by
  let m := ⌈dist x y⌉₊
  have hm : dist x y ≤ (m : ℝ) * 1 := by rw [mul_one]; exact Nat.le_ceil _
  obtain ⟨c,h₀,h₁,hs,_⟩ := h.subdivide_to y x zero_lt_one hm
  exact ⟨m,c,h₀,h₁,fun i _ => hs i, by rw [add_comm]; exact (Nat.ceil_lt_add_one dist_nonneg).le⟩

/-- Uniform control near the diagonal turns into coarse control at
every fixed radius, with no assumption of a Lipschitz conjugacy. -/
theorem HasSegments.coarse_of_local (h : HasSegments W) {P : W → S}
    {r : ℝ} (hr : 0 < r) (hP : ∀ x y, dist x y ≤ r → dist (P x) (P y) ≤ 1)
    (R : ℝ) : ∃ b : ℝ, 0 < b ∧ ∀ x y, dist x y ≤ R → dist (P x) (P y) < b := by
  obtain ⟨N,hN⟩ := exists_nat_gt (R/r)
  refine ⟨N + 1, by positivity, ?_⟩
  intro x y hxy
  obtain ⟨c,h₀,h₁,hs,_⟩ := h.subdivide_to y x hr
    (hxy.trans ((div_lt_iff₀ hr).mp hN).le)
  have hb (n : ℕ) : dist (P (c 0)) (P (c n)) ≤ (n : ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      exact (dist_triangle _ _ _).trans (add_le_add ih (hP _ _ (hs n)))
  rw [← h₀,← h₁]
  exact (hb N).trans_lt (lt_add_one _)

theorem HasSegments.coarse (h : HasSegments W) {P : W → S} (hP : UniformContinuous P)
    (R : ℝ) : ∃ b : ℝ, 0 < b ∧ ∀ x y, dist x y ≤ R → dist (P x) (P y) < b := by
  obtain ⟨r,hr,hs⟩ := Metric.uniformContinuous_iff.mp hP 1 zero_lt_one
  exact h.coarse_of_local (half_pos hr)
    (fun _ _ hxy => (hs (hxy.trans_lt (half_lt_self hr))).le) R

variable [MeasurableSpace W] {v : W → ℝ} {ν μ : Measure W} [IsFiniteMeasure μ]
    {d : ℕ} {A D Λ ρ : ℝ}

namespace LocalPoincare

/-- Two neighboring averages at the same scale are both compared to
one parent average at twice that scale. -/
theorem adjacent (h : LocalPoincare v ν μ d A D Λ ρ) {x y : W}
    (hxy : dist x y ≤ ρ) :
    |(⨍ z in ball y ρ, v z ∂ν) - (⨍ z in ball x ρ, v z ∂ν)| ≤
      2 * (D^2 * A) * (μ.real (ball x ((1 + 2 * Λ) * ρ)))^((d : ℝ)⁻¹) := by
  have hs (w : W) (hw : dist x w ≤ ρ) :=
    h.step (x := x) (c := x) (z := w) (r := 2*ρ) (by have := h.radius; positivity)
      le_rfl (by rw [dist_self]; exact h.radius.le) (by linarith)
  have hx : dist x x ≤ ρ := by rw [dist_self]; exact h.radius.le
  have h₁ := hs y hxy
  have h₂ := hs x hx
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h₁ h₂
  rw [mul_assoc 2, two_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ (by rwa [abs_sub_comm]))

/-- Chain a bounded number of local comparisons in a fixed neighborhood
of the initial center. Only the latter neighborhood is charged. -/
theorem bounded_shift (h : LocalPoincare v ν μ d A D Λ ρ) (seg : HasSegments W)
    (hd : 1 ≤ d) {B : ℝ} {N : ℕ} (hN : B ≤ (N : ℝ) * ρ)
    {x y : W} (hxy : dist y x ≤ B) :
    |(⨍ z in ball y ρ, v z ∂ν) - (⨍ z in ball x ρ, v z ∂ν)| ^ d ≤
      ((N : ℝ) * (2 * (D^2 * A))) ^ d *
        μ.real (ball x (B + (1 + 2 * Λ) * ρ)) := by
  let U := fun p => ⨍ z in ball p ρ, v z ∂ν
  let T := ball x (B + (1 + 2 * Λ) * ρ)
  let M := 2 * (D^2 * A)
  have hM : 0 ≤ M := by unfold M; have := h.constant; positivity
  obtain ⟨c,h₀,h₁,hs,hc⟩ := seg.subdivide_to x y h.radius (hxy.trans hN)
  have hb (n : ℕ) : |U (c 0) - U (c n)| ≤
      (n : ℝ) * (M * (μ.real T)^((d : ℝ)⁻¹)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hsub : ball (c n) ((1 + 2 * Λ) * ρ) ⊆ T := by
        apply ball_subset_ball'
        linarith [hc n]
      have hm := Real.rpow_le_rpow measureReal_nonneg (measureReal_mono (μ := μ) hsub)
        (show 0 ≤ (d : ℝ)⁻¹ by positivity)
      rw [Nat.cast_succ,add_mul,one_mul]
      refine (abs_sub_le _ (U (c n)) _).trans (add_le_add ih ?_)
      rw [abs_sub_comm]
      exact (h.adjacent (hs n)).trans (mul_le_mul_of_nonneg_left hm hM)
  have hu := hb N
  rw [h₀,h₁,← mul_assoc] at hu
  apply (pow_le_pow_left₀ (abs_nonneg _) hu d).trans_eq
  rw [mul_pow,Real.rpow_inv_natCast_pow measureReal_nonneg (show d ≠ 0 by omega)]

end LocalPoincare

end OneSided
