module

public import OneSided.ModelSpectrum
public import OneSided.AbelianModel

/-!
# From the distortion limit to an abelian model Lie algebra

The model, the list of its stable eigenvalues, the energy comparison,
the lattice and the logarithmic coordinates are inputs. In particular
this file does not construct a conjugacy. The spectrum used by the
energy argument is tied to the very same bracket-preserving operator
used in the Lie algebra argument.
-/

@[expose] public section

open Filter Topology LieModule
namespace OneSided

variable {X E : Type} [MetricSpace X] [CompactSpace X] [Nonempty X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] {f : X → X}
  {S : Type*} [Group S] [MetricSpace S] [IsIsometricSMul S S]
  [MeasurableSpace S] [OpensMeasurableSpace S]
  {𝕜 M : Type*} [NormedField 𝕜] [IsAlgClosed 𝕜] [LieRing M] [LieAlgebra ℝ M]
  [LieAlgebra 𝕜 M] [FiniteDimensional 𝕜 M]
  {L G : Type*} [LieRing L] [LieAlgebra ℝ L] [Group G]

/-- Conditional conclusion of §§8.3–8.4. The norms of the listed eigenvalues
determine the rates in the comparison hypothesis. Every eigenvalue of A is
either on that list or strictly expanding. -/
theorem abelian_model_of_eq11
    [TopologicalSpace G] [LieModule.IsNilpotent L L]
    [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
    [FiniteDimensional ℝ L]
    (C : Cocycle f E) (h : C.Equation11)
    (ι : L →ₗ⁅ℝ⁆ M) (A : Module.End 𝕜 M)
    (hA : ∀ x y, A ⁅x, y⁆ = ⁅A x, A y⁆)
    {d : ℕ} (σ : Fin d → 𝕜) (hσ : ∀ i, 0 < ‖σ i‖)
    (hspec : ∀ α : 𝕜, A.HasEigenvalue α → (∃ i, σ i = α) ∨ 1 < ‖α‖)
    {a : ℝ} (cmp : ModelComparison S C.Ks (fun i => Real.log ‖σ i‖⁻¹) a)
    (Λ : Subgroup G) (hd : IsDiscrete (Λ : Set G)) (T : G ≃* G)
    (hT : ∀ x ∈ Λ, T x ∈ Λ)
    (logG : G → L) (hsurj : Function.Surjective logG) (hcont : Continuous logG)
    (hmul : ∀ x y, logG (x * y) - logG x - logG y ∈ lowerCentralSeries ℝ L L 1)
    (hcomm : ∀ x y, Commute x y → ⁅logG x, logG y⁆ = (0 : L))
    (hcompact : ∃ K : Set G, IsCompact K ∧ ∀ x, ∃ u ∈ K, ∃ b ∈ Λ, u * b = x)
    (hunstable : ∀ g, ι (logG g) ∈ (⨆ α : 𝕜, ⨆ _ : 1 < ‖α‖, A.maxGenEigenspace α) →
      Tendsto (fun n : ℕ => T^[n] g) atTop (𝓝 1)) :
    (∀ i, ‖σ i‖ = Real.exp (-a)) ∧ IsLieAbelian L := by
  obtain ⟨hr,hr',heq⟩ := model_modulus_of_eq11 C h cmp (fun i => ‖σ i‖) hσ (fun _ => rfl)
  refine ⟨heq, abelian_model_of_single_modulus ι A hA hr hr' ?_ Λ hd T hT
    logG hsurj hcont hmul hcomm hcompact hunstable⟩
  intro α hα
  rcases hspec α hα with ⟨i,rfl⟩ | hu
  · exact Or.inl (heq i)
  · exact Or.inr hu

end OneSided
