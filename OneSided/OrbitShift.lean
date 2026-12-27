module

public import OneSided.OrbitLimits
public import Mathlib.Tactic.Ring

/-!
# Dynamics on paths with contracting forward images

The inverse Lipschitz constant controls the initial image of a pulled
path. At later times the bound comes from the original path with its
indices shifted. We choose H large enough that H times θ is at least one.
-/

@[expose] public section

open Set Function unitInterval
namespace OneSided.Reach

variable {M : Type} [MetricSpace M] {g : M ≃ₜ M} {θ L H : ℝ} {x y : M}

/-- Advancing a path multiplies its speed bound by the contraction factor. -/
theorem forward (h : Reach g θ L x y) : Reach g θ (θ * L) (g x) (g y) := by
  obtain ⟨c,hc⟩ := h
  refine ⟨g ∘ c, by simp [hc.1], by simp [hc.2.1], ?_⟩
  intro n s t
  simpa only [Function.comp_apply, iterate_succ_apply, pow_succ, mul_assoc] using hc.2.2 (n+1) s t

/-- Pull a path back by one step, retaining the same exponential rate. -/
theorem pull (h : Reach g θ L (g x) (g y)) (hθ : 0 ≤ θ) (hL : 0 ≤ L)
    (hH : 1 ≤ H) (hHθ : 1 ≤ H * θ)
    (hi : ∀ p q, dist (g.symm p) (g.symm q) ≤ H * dist p q) :
    Reach g θ (H * L) x y := by
  obtain ⟨c,hc⟩ := h
  refine ⟨g.symm ∘ c, by simp [hc.1], by simp [hc.2.1], ?_⟩
  intro n s t
  cases n with
  | zero =>
    have h0 : dist (c s) (c t) ≤ L * dist s t := by simpa using hc.2.2 0 s t
    simpa only [iterate_zero_apply, Function.comp_apply, pow_zero, one_mul, mul_assoc] using
      (hi (c s) (c t)).trans (mul_le_mul_of_nonneg_left h0 (zero_le_one.trans hH))
  | succ n =>
    simp only [Function.comp_apply, iterate_succ_apply, g.apply_symm_apply]
    apply (hc.2.2 n s t).trans
    calc
      _ ≤ (H * θ) * (θ ^ n * L * dist s t) :=
        le_mul_of_one_le_left (mul_nonneg (mul_nonneg (pow_nonneg hθ n) hL) dist_nonneg) hHθ
      _ = _ := by ring

/-- Pulling back by n iterates costs at most H to the power n. -/
theorem pull_iterate {n : ℕ} (h : Reach g θ L (g^[n] x) (g^[n] y))
    (hθ : 0 ≤ θ) (hL : 0 ≤ L) (hH : 1 ≤ H) (hHθ : 1 ≤ H * θ)
    (hi : ∀ p q, dist (g.symm p) (g.symm q) ≤ H * dist p q) :
    Reach g θ (H ^ n * L) x y := by
  induction n generalizing x y with
  | zero => simpa using h
  | succ n ih =>
    rw [iterate_succ_apply, iterate_succ_apply] at h
    rw [pow_succ', mul_assoc]
    exact (ih h).pull hθ (mul_nonneg (pow_nonneg (zero_le_one.trans hH) n) hL) hH hHθ hi

end OneSided.Reach
