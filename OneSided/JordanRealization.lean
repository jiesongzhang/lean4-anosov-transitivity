module

public import OneSided.JordanDerivative
public import OneSided.JordanClassification

/-!
# The Anosov splitting for the integral Jordan automorphism

The flat Riemannian metric gives the tangent norms. The derivative
and its stable restriction come from the smooth map on the torus.
-/

@[expose] public section
noncomputable section
open Manifold Bundle Function
open scoped ContDiff
namespace OneSided.Jordan
open FlatTorus

local notation "I" => 𝓘(ℝ,Space)

variable (A : SL)

theorem smooth : ContMDiff I I ∞ (toral A) := flatAtlas.forward (semiconj A)
theorem smooth_inverse : ContMDiff I I ∞ (toral A).symm := flatAtlas.backward (semiconj A)

theorem smooth₂ : ContMDiff I I 2 (toral A) := (smooth A).of_le (by simp)
theorem smooth₂_inverse : ContMDiff I I 2 (toral A).symm := (smooth_inverse A).of_le (by simp)

theorem diff : MDifferentiable I I (toral A) := (smooth₂ A).mdifferentiable (by norm_num)
theorem diff_inverse : MDifferentiable I I (toral A).symm :=
  (smooth₂_inverse A).mdifferentiable (by norm_num)

theorem tangent (n : ℕ) (x : Torus) (v : TangentSpace I x) :
    tangentSpaceCastModel I ((toral A)^[n] x) (mfderiv I I ((toral A)^[n]) x v) =
      (lift (linear A)^n) (tangentSpaceCastModel I x v) :=
  flatAtlas.tangent_pow (semiconj A) n x v

theorem norm_tangent (x : Torus) (v : TangentSpace I x) :
    ‖v‖ = ‖tangentSpaceCastModel I x v‖ := flatAtlas.norm_cast x v

namespace Spectrum
variable {A} (D : Spectrum A)

theorem anosov : AnosovSplitting I (toral A) (fiber (axis D.v)) (fiber (axis D.w)) :=
  flatAtlas.splitting (semiconj A) norm_tangent D.split
    (invariant_of_map (maps_axis (linear A) D.pos D.stable))
    (invariant_of_map (maps_axis (linear A) (inv_pos.mpr D.pos) D.unstable)) D.bounds

include D in
theorem rank_stable (x : Torus) :
    Module.finrank ℝ (stableSpace I (toral A) x) = 2 := by
  rw [← D.anosov.stable_eq x,fiber_rank,rank_axis D.v_ne]

theorem rank_unstable (x : Torus) :
    Module.finrank ℝ (fiber (axis D.w) x) = 2 := by
  rw [fiber_rank,rank_axis D.w_ne]

theorem orthonormal_formula : D.Formula (diff A) (diff_inverse A) :=
  D.formula _ _ flatAtlas norm_tangent D.anosov

theorem actual_growth : D.Growth (diff A) (diff_inverse A) :=
  (D.growth_on_torus _ _ flatAtlas norm_tangent D.anosov).1

include D in
theorem actual_equation11 : stableSpace.Equation11 (diff A) (diff_inverse A) :=
  (D.growth_on_torus _ _ flatAtlas norm_tangent D.anosov).2

theorem actual_Ks : stableSpace.Ks (diff A) (diff_inverse A) = D.Ks :=
  D.actual_growth.2.1

include D in
theorem actual_unbounded :
    ¬ BddAbove (Set.range (stableSpace.Ks (diff A) (diff_inverse A))) := by
  rw [D.actual_Ks]
  exact D.unbounded

end Spectrum
end OneSided.Jordan
