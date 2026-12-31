module

public import OneSided.SpectrumBridgeGlobalShadow
public import OneSided.StableRoots
public import Mathlib.Tactic.Module

/-!
# Automatic hyperbolicity from a uniform bound on bounded orbit pairs

A unit eigenvalue gives a real plane (or a line) of bounded displacements.
Every multiple gives another bounded orbit pair. A uniform diameter bound
on all these pairs is impossible in a proper space with global coordinates.
-/

@[expose] public section
open Function Set Metric Dynamics
namespace OneSided.SpectrumBridge

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Y : Type*} [Group Y] [MetricSpace Y] [ProperSpace Y] [IsIsometricSMul Y Y]
    {F : Y ≃ₜ Y}

theorem vanishes_of_bounded_line (x : X) (D : ℝ) (h : ∀ t : ℝ, ‖t • x‖ ≤ D) : x = 0 := by
  by_contra hn
  have hp := norm_pos_iff.mpr hn
  have hh := h ((|D|+1)/‖x‖)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),div_mul_cancel₀ _ hp.ne'] at hh
  linarith [le_abs_self D]

theorem automatic_hyperbolicity (A : X ≃L[ℝ] X) (e : X ≃ₜ Y)
    (h : ∀ x v, F (x * e v) = F x * e (A v))
    (hu : ∃ C : ℝ, ∀ y z : Y, (∃ R : ℝ, ∀ n : ℤ, dist ((F^n) y) ((F^n) z) ≤ R) →
      dist y z ≤ C) :
    LiftHyperbolic A.toLinearEquiv.toLinearMap := by
  rintro z ⟨x,y,hne,hx,hy⟩ hz
  change A x = _ at hx
  change A y = _ at hy
  have he (c) : A (rotatePair x y c) = rotatePair x y (z*c) := by
    unfold rotatePair
    rw [map_sub,map_smul,map_smul,hx,hy,Complex.mul_re,Complex.mul_im]
    module
  obtain ⟨C,hC⟩ := hu
  obtain ⟨D,hD⟩ := ((isCompact_closedBall (1:Y) C).image e.symm.continuous).isBounded.exists_norm_le
  have hc : Continuous (fun c : ℂ => e (rotatePair x y c)) :=
    e.continuous.comp ((Complex.continuous_re.smul continuous_const).sub
      (Complex.continuous_im.smul continuous_const))

  have hb (c : ℂ) : ‖rotatePair x y c‖ ≤ D := by
    let b (n : ℤ) := e (rotatePair x y (z^n * c))
    let u (n : ℤ) := (F^n) 1 * b n
    have hu' (n : ℤ) : F (u n) = u (n+1) := by
      unfold u b
      rw [h,he,← mul_assoc,show n+1 = 1+n by omega,homeomorph_zpow_add_apply,zpow_one,
        zpow_add₀ (show z ≠ 0 by intro h0; simp [h0] at hz),zpow_one]
    obtain ⟨R,hR⟩ := (isBounded_iff_subset_closedBall (1:Y)).mp
      ((isCompact_closedBall (0:ℂ) ‖c‖).image hc).isBounded
    have hh (n : ℤ) : dist ((F^n) (u 0)) ((F^n) 1) ≤ R := by
      have hr : b n ∈ closedBall (1:Y) R := by
        apply hR
        apply mem_image_of_mem
        rw [mem_closedBall_zero_iff,norm_mul,norm_zpow,hz,one_zpow,one_mul]
      rw [power_orbit F hu']
      unfold u
      simpa only [mul_one] using
        (dist_mul_left ((F^n) 1) (b n) 1).trans_le (mem_closedBall.mp hr)
    have h₁ : e (rotatePair x y c) ∈ closedBall 1 C := by
      simpa [mem_closedBall,u,b] using hC (u 0) 1 ⟨R,hh⟩
    simpa only [e.symm_apply_apply] using hD _ (mem_image_of_mem e.symm h₁)
  have h₁ : x = 0 := vanishes_of_bounded_line x D (fun t => by
    simpa [rotatePair] using hb t)
  have h₂ : y = 0 := vanishes_of_bounded_line y D (fun t => by
    simpa [rotatePair,h₁,Complex.mul_im] using hb ((t:ℂ) * Complex.I))
  exact hne.elim (fun hx' => hx' h₁) (fun hy' => hy' h₂)

theorem automatic_affine (A : X ≃L[ℝ] X) (e : X ≃ₜ Y) {L : Y ≃ₜ* Y}
    (h : Semiconj e A L) (a : Y) (hf : ∀ x, F x = a * L x)
    (hu : ∃ C : ℝ, ∀ y z : Y, (∃ R : ℝ, ∀ n : ℤ, dist ((F^n) y) ((F^n) z) ≤ R) →
      dist y z ≤ C) :
    LiftHyperbolic A.toLinearEquiv.toLinearMap := by
  refine automatic_hyperbolicity A e (F := F) ?_ hu
  intro x v
  rw [hf,hf,h,map_mul,mul_assoc]

end OneSided.SpectrumBridge
