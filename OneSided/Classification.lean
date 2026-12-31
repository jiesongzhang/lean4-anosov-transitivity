module

public import OneSided.AffineClassification
public import OneSided.VectorModelContraction
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# From the stable energy comparison to a finite affine quotient of a torus

The input still includes the algebraic model on a group cover. The Lie
algebra need not be abelian and the continuous logarithm need not be
additive. No input specifies a torus, a lattice, an inverse contraction
estimate on the ambient unstable algebra, or an action on the torus.
-/

@[expose] public section
open Function Module LieModule
namespace OneSided

variable {X G Γ V M : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
    [Group Γ] [LieRing V] [LieAlgebra ℝ V] [TopologicalSpace V]
    [LieRing M] [LieAlgebra ℝ M] [LieAlgebra ℂ M]

/-- The global logarithm, its laws modulo Lie brackets, and a faithful
complex representation of the actual time-one automorphism. -/
structure LogModel {f : X ≃ₜ X} (D : AffineCover f G Γ)
    (V M : Type*) [LieRing V] [LieAlgebra ℝ V] [TopologicalSpace V]
    [LieRing M] [LieAlgebra ℝ M] [LieAlgebra ℂ M] where
  log : G ≃ₜ V
  mul : ∀ x y, log (x * y) - log x - log y ∈ lowerCentralSeries ℝ V V 1
  comm : ∀ x y, Commute x y → ⁅log x, log y⁆ = (0 : V)
  ι : V →ₗ⁅ℝ⁆ M
  faithful : Injective ι
  A : End ℂ M
  lie : ∀ x y, A ⁅x, y⁆ = ⁅A x, A y⁆
  equivariant : ∀ x, ι (log (D.L x)) = A (ι (log x))

namespace LogModel

variable [IsTopologicalGroup G] [LieModule.IsNilpotent V V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
    [IsScalarTower ℝ ℂ M] [FiniteDimensional ℂ M]

section Algebra
variable [CompactSpace X] {f : X ≃ₜ X} {D : AffineCover f G Γ} (J : LogModel D V M)

/-- Classification given equality of the stable moduli. All lattice
hypotheses of the older Lie algebra theorem are now consequences. -/
theorem of_single_modulus {r : ℝ} (hr : 0 < r) (hlt : r < 1)
    (hspec : ∀ z, J.A.HasEigenvalue z → ‖z‖ = r ∨ 1 < ‖z‖) :
    IsLieAbelian V ∧ (∀ x y : G, Commute x y) ∧
      Nonempty (TorusClassification f (finrank ℝ V) (Γ ⧸ D.N) r) := by
  let e := J.log.trans (Module.finBasis ℝ V).equivFunL.toHomeomorph
  have : ConnectedSpace G := e.connectedSpace_iff.mpr inferInstance
  have : LocallyCompactSpace G := e.isOpenEmbedding.locallyCompactSpace
  have hT (x : G) : J.A (J.ι (J.log (D.L.symm x))) = J.ι (J.log x) := by
    rw [← J.equivariant,ContinuousMulEquiv.apply_symm_apply]
  have ab := abelian_model_of_intertwining J.ι J.faithful J.A J.lie hr hlt hspec
    D.lattice D.discrete D.L.symm.toMulEquiv D.inv_mem J.log J.mul J.comm D.cocompact hT
  let U := VectorLog.of_isLieAbelian J.log J.mul ab
  exact ⟨ab,U.commute,D.classification_of_log U J.ι.toLinearMap J.faithful J.A
    J.equivariant hlt hspec⟩

end Algebra
end LogModel

section Comparison
variable {Y E : Type} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    [IsTopologicalGroup G] [LieModule.IsNilpotent V V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
    [IsScalarTower ℝ ℂ M] [FiniteDimensional ℂ M]
    {S : Type*} [Group S] [MetricSpace S] [IsIsometricSMul S S]
    [MeasurableSpace S] [OpensMeasurableSpace S]
    {f : Y ≃ₜ Y} {D : AffineCover f G Γ}

/-- Conditional classification for the original map. The same list of
moduli controls the analytic cost and exhausts the nonexpanding spectrum
of the bracket-preserving operator in the given logarithmic coordinates. -/
theorem classification_of_eq11 (C : Cocycle (⇑f) E) (h : C.Equation11)
    (J : LogModel D V M) {d : ℕ} (σ : Fin d → ℂ) (hσ : ∀ i, 0 < ‖σ i‖)
    (hspec : ∀ z, J.A.HasEigenvalue z → (∃ i, σ i = z) ∨ 1 < ‖z‖)
    {a : ℝ} (cmp : ModelComparison S C.Ks (fun i => Real.log ‖σ i‖⁻¹) a) :
    (∀ i, ‖σ i‖ = Real.exp (-a)) ∧ IsLieAbelian V ∧ (∀ x y : G, Commute x y) ∧
      Nonempty (TorusClassification f (finrank ℝ V) (Γ ⧸ D.N) (Real.exp (-a))) := by
  obtain ⟨hr,hlt,heq⟩ := model_modulus_of_eq11 C h cmp (fun i => ‖σ i‖) hσ (fun _ => rfl)
  refine ⟨heq,J.of_single_modulus hr hlt ?_⟩
  intro z hz
  rcases hspec z hz with ⟨i,rfl⟩ | hu
  · exact Or.inl (heq i)
  · exact Or.inr hu

end Comparison
end OneSided
