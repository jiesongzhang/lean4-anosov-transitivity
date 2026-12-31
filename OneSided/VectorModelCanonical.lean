module

public import OneSided.VectorModelOrbit
public import OneSided.VectorModelAutomorphism
public import OneSided.Classification
public import Mathlib.Algebra.Lie.BaseChange

/-!
# The complexified operator and logarithmic model, with no spectral input

The real Lie algebra sits in its actual scalar extension. Its inclusion
is faithful by the real-part projection. The linear operator used for
energy comparisons is obtained by complexifying the very same group
automorphism that acts on the given affine cover.
-/

@[expose] public section
noncomputable section

open Function Module
open scoped TensorProduct
namespace OneSided

section Inclusion
variable (L : Type*) [LieRing L] [LieAlgebra ℝ L]

/-- The real Lie algebra inside its complexification. -/
def complexLieInclusion : L →ₗ⁅ℝ⁆ (ℂ ⊗[ℝ] L) where
  toLinearMap := TensorProduct.mk ℝ ℂ L 1
  map_lie' := by
    intro x y
    change (1 : ℂ) ⊗ₜ[ℝ] ⁅x, y⁆ = ⁅(1 : ℂ) ⊗ₜ[ℝ] x, (1 : ℂ) ⊗ₜ[ℝ] y⁆
    rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul]

theorem complexLieInclusion_injective : Injective (complexLieInclusion L) := by
  intro x y h
  change (1 : ℂ) ⊗ₜ[ℝ] x = (1 : ℂ) ⊗ₜ[ℝ] y at h
  have he := congrArg ((TensorProduct.lid ℝ L) ∘
    (TensorProduct.map Complex.reLm (LinearMap.id : L →ₗ[ℝ] L))) h
  simpa using he

end Inclusion

namespace ExponentialChart

variable {G L : Type*} [Group G] [TopologicalSpace G] [LieRing L] [LieAlgebra ℝ L]
    [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
    [FiniteDimensional ℝ L] (E : ExponentialChart G L)

/-- The actual complexification of the automorphism in exponential coordinates. -/
def complexLinear (F : G ≃ₜ* G) : End ℂ (ℂ ⊗[ℝ] L) :=
  (E.linear F).toLinearEquiv.toLinearMap.baseChange ℂ

@[simp] theorem complexLinear_tmul (F : G ≃ₜ* G) (z : ℂ) (X : L) :
    E.complexLinear F (z ⊗ₜ[ℝ] X) = z ⊗ₜ[ℝ] E.linear F X :=
  LinearMap.baseChange_tmul _ _ _

/-- Equivariance on real points follows from the definition. -/
theorem complexLinear_log (F : G ≃ₜ* G) (x : G) :
    complexLieInclusion L (E.log (F x)) = E.complexLinear F (complexLieInclusion L (E.log x)) := by
  change (1 : ℂ) ⊗ₜ[ℝ] E.log (F x) = E.complexLinear F ((1 : ℂ) ⊗ₜ[ℝ] E.log x)
  rw [E.complexLinear_tmul, E.linear_log]

theorem complexLinear_bracket (F : G ≃ₜ* G) (x y : ℂ ⊗[ℝ] L) :
    E.complexLinear F ⁅x, y⁆ = ⁅E.complexLinear F x, E.complexLinear F y⁆ := by
  let B := LieAlgebra.ExtendScalars.map (AlgHom.id ℝ ℂ) (E.lie F).toLieHom
  have he (z : ℂ ⊗[ℝ] L) : E.complexLinear F z = B z := by
    refine z.inductionOn ?_ ?_
    · intro a u
      rw [E.complexLinear_tmul]
      rfl
    · intro a b ha hb
      rw [map_add, map_add, ha, hb]
  rw [he, he, he, B.map_lie]

variable {X Γ : Type*} [TopologicalSpace X] [Group Γ] {f : X ≃ₜ X}
    [LieModule.IsNilpotent L L] (D : AffineCover f G Γ)

/-- No independent choice of logarithmic laws, representation, or
bracket-preserving endomorphism remains. -/
def toLogModel : LogModel D L (ℂ ⊗[ℝ] L) where
  log := E.log
  mul := E.mul_mod_derived
  comm := E.log_commute
  ι := complexLieInclusion L
  faithful := complexLieInclusion_injective L
  A := E.complexLinear D.L
  lie := E.complexLinear_bracket D.L
  equivariant := E.complexLinear_log D.L

/-- The algebraic end of the proof with the actual complexified spectrum. -/
theorem classification_of_single_modulus [CompactSpace X] [IsTopologicalGroup G] {r : ℝ}
    (hr : 0 < r) (hlt : r < 1)
    (hspec : ∀ z, (E.complexLinear D.L).HasEigenvalue z → ‖z‖ = r ∨ 1 < ‖z‖) :
    IsLieAbelian L ∧ (∀ x y : G, Commute x y) ∧
      Nonempty (TorusClassification f (finrank ℝ L) (Γ ⧸ D.N) r) :=
  (E.toLogModel D).of_single_modulus hr hlt hspec

section Comparison
variable {Y B : Type} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [Nontrivial B]
    {S : Type*} [Group S] [MetricSpace S] [IsIsometricSMul S S]
    [MeasurableSpace S] [OpensMeasurableSpace S]
    {g : Y ≃ₜ Y} [IsTopologicalGroup G]

/-- Conditional classification from the distortion limit for the actual
complexification, with no assumed logarithm congruence, commutator
criterion, intertwining matrix or unstable contraction estimate. -/
theorem classification_of_eq11 (D : AffineCover g G Γ) (C : Cocycle (⇑g) B)
    (h : C.Equation11) {d : ℕ} (σ : Fin d → ℂ) (hσ : ∀ i, 0 < ‖σ i‖)
    (hspec : ∀ z, (E.complexLinear D.L).HasEigenvalue z → (∃ i, σ i = z) ∨ 1 < ‖z‖)
    {a : ℝ} (cmp : ModelComparison S C.Ks (fun i => Real.log ‖σ i‖⁻¹) a) :
    (∀ i, ‖σ i‖ = Real.exp (-a)) ∧ IsLieAbelian L ∧ (∀ x y : G, Commute x y) ∧
      Nonempty (TorusClassification g (finrank ℝ L) (Γ ⧸ D.N) (Real.exp (-a))) :=
  OneSided.classification_of_eq11 C h (E.toLogModel D) σ hσ hspec cmp

end Comparison
end ExponentialChart
end OneSided
