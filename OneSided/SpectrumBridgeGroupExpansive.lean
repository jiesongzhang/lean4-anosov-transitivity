module

public import OneSided.SpectrumBridgeGlobalShadow

/-!
# Bounded expansivity for affine dynamics in logarithmic coordinates

The pair displacement in a left-invariant metric evolves by the linear
part alone. Properness bounds its logarithm. The full-orbit argument
therefore applies without a metric comparison at large distances.
-/

@[expose] public section

open Function Set Metric Module Dynamics
namespace OneSided.SpectrumBridge

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {Y : Type*} [Group Y] [MetricSpace Y] [ProperSpace Y] [IsIsometricSMul Y Y]
    {F : Y ≃ₜ Y} (A : X ≃L[ℝ] X) (hA : LiftHyperbolic A.toLinearEquiv.toLinearMap)

/-- It suffices that logarithmic pair displacements obey the linear
equation. No group homomorphism property of the logarithm is required. -/
theorem displacement_expansive (A : X ≃L[ℝ] X) (hA : LiftHyperbolic A.toLinearEquiv.toLinearMap)
    (e : Y ≃ₜ X) (h : ∀ x y, e ((F x)⁻¹ * F y) = A (e (x⁻¹*y))) :
    BoundedExpansive F := by
  rintro x y ⟨C,hC⟩
  let z (n : ℤ) := ((F^n) x)⁻¹ * (F^n) y
  have he (n) : z n ∈ closedBall 1 C := by
    rw [mem_closedBall,← dist_mul_left ((F^n) x)]
    unfold z
    rw [mul_inv_cancel_left,mul_one,dist_comm]
    exact hC _
  have h₁ : A (e 1) = e 1 := by simpa only [inv_mul_cancel] using (h 1 1).symm
  let u (n : ℤ) := e (z n) - e 1
  have hu (n) : A (u n) = u (n+1) := by
    unfold u z
    rw [add_comm n,homeomorph_zpow_add_apply,homeomorph_zpow_add_apply,zpow_one,
      h,map_sub,h₁]
  have hc : Continuous (fun v : Y => e v - e 1) := e.continuous.sub continuous_const
  obtain ⟨R,hR⟩ := ((isCompact_closedBall (1:Y) C).image hc).isBounded.exists_norm_le
  have hz := hyperbolic_bounded_zero A hA hu ⟨R,fun n => hR _ (mem_image_of_mem _ (he n))⟩
  have hz' : z 0 = 1 := e.injective (sub_eq_zero.mp hz)
  simpa only [z,zpow_zero,Homeomorph.one_apply,inv_mul_eq_one] using hz'

include hA in
theorem affine_expansive (e : Y ≃ₜ X) {L : Y ≃ₜ* Y}
    (h : Semiconj e L A) (a : Y) (hf : ∀ x, F x = a * L x) :
    BoundedExpansive F := by
  apply displacement_expansive A hA e
  intro x y
  rw [hf,hf,mul_inv_rev,mul_assoc,inv_mul_cancel_left,← map_inv,← map_mul,h]

include hA in
theorem group_expansive (e : Y ≃ₜ X) {L : Y ≃ₜ* Y} (h : Semiconj e L A) :
    BoundedExpansive L.toHomeomorph :=
  affine_expansive A hA e h 1 (fun _ => (one_mul _).symm)

end OneSided.SpectrumBridge
