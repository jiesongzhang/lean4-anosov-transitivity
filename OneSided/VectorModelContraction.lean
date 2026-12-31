module

public import OneSided.VectorModelDecay
public import OneSided.ModelRigidity

/-!
# Recovering the contraction input from the model conjugacy

The group automorphism T acts in inverse time, whereas A acts in forward
time on an algebraic complexification. An injective intertwiner suffices.
The real left inverse of the intertwiner reduces every limit to a scalar
line. Thus no topology is needed on the complexification.
-/

@[expose] public section

namespace OneSided
open Filter Topology Module Module.End LieModule

section Intertwining
variable {𝕜 M V G : Type*} [NormedField 𝕜] [AddCommGroup M] [Module 𝕜 M]

/-- A hyperbolic spectrum with nonzero common stable modulus excludes
both a kernel and a nonzero fixed point. -/
theorem no_kernel_or_fixed_of_single_modulus (A : End 𝕜 M)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hspec : ∀ α : 𝕜, A.HasEigenvalue α → ‖α‖ = r ∨ 1 < ‖α‖) :
    Function.Injective A ∧ ∀ v, A v = v → v = 0 := by
  constructor
  · apply LinearMap.ker_eq_bot.mp
    by_contra h
    have hzero : A.HasEigenvalue 0 := by rwa [hasEigenvalue_iff, eigenspace_zero]
    have h' := hspec 0 hzero
    rw [norm_zero] at h'
    exact h'.elim hr.ne (not_lt_of_ge zero_le_one)
  · intro v hv
    by_contra h
    have hone : A.HasEigenvalue 1 :=
      hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr (by rw [hv, one_smul]), h⟩
    have h' := hspec 1 hone
    rw [norm_one] at h'
    exact h'.elim hr'.ne' (lt_irrefl _)

variable [AddCommGroup V] [Module ℝ V] [Module ℝ M] [Group G]

/-- Equivariance at the group identity fixes the origin, provided A has
no nonzero fixed vector. -/
theorem log_one_of_intertwining (ι : V →ₗ[ℝ] M) (hi : Function.Injective ι)
    (A : End 𝕜 M) (hfix : ∀ v, A v = v → v = 0)
    (log : G → V) (T : G ≃* G) (hAT : ∀ x, A (ι (log (T x))) = ι (log x)) :
    log 1 = 0 := by
  have h := hAT 1
  rw [map_one] at h
  exact hi ((hfix _ h).trans (map_zero ι).symm)

variable [TopologicalSpace G] [Algebra ℝ 𝕜] [ContinuousSMul ℝ 𝕜] [FiniteDimensional ℝ 𝕜]
    [IsScalarTower ℝ 𝕜 M] [FiniteDimensional 𝕜 M]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]

/-- The inverse map on the group contracts exactly as needed by the
discrete commutator argument. No estimate for inverse iterates is an input. -/
theorem unstable_contraction_of_intertwining (ι : V →ₗ[ℝ] M) (hi : Function.Injective ι)
    (A : End 𝕜 M) (hinj : Function.Injective A)
    (log : G ≃ₜ V) (h1 : log 1 = 0) (T : G ≃* G)
    (hAT : ∀ x, A (ι (log (T x))) = ι (log x)) (g : G)
    (hg : ι (log g) ∈ (⨆ α : 𝕜, ⨆ _ : 1 < ‖α‖, A.maxGenEigenspace α)) :
    Tendsto (fun n : ℕ => T^[n] g) atTop (𝓝 1) := by
  let B : End 𝕜 M := (LinearEquiv.ofInjectiveEndo A hinj).symm.toLinearMap
  have hab : A * B = 1 := LinearEquiv.ofInjectiveEndo_right_inv A hinj
  have hba : B * A = 1 := LinearEquiv.ofInjectiveEndo_left_inv A hinj
  let P := ι.leftInverse.toAddMonoidHom
  have hP (x : M) : Continuous (fun z : 𝕜 => P (z • x)) :=
    (ι.leftInverse.comp ((LinearMap.toSpanSingleton 𝕜 M x).restrictScalars ℝ)).continuous_of_finiteDimensional
  have he (n : ℕ) : (B ^ n) (ι (log g)) = ι (log (T^[n] g)) := by
    induction n with
    | zero => rw [pow_zero, one_apply_eq_self, Function.iterate_zero_apply]
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, Function.iterate_succ_apply']
      apply hinj
      rw [hAT, ← mul_apply_eq_comp, hab, one_apply_eq_self]
  rw [log.isInducing.tendsto_nhds_iff, h1]
  apply (tendsto_projected_pow_of_expanding A B hab hba P hP hg).congr'
  exact Eventually.of_forall fun n => by
    change ι.leftInverse ((B ^ n) (ι (log g))) = log (T^[n] g)
    rw [he]
    exact LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hi) _

end Intertwining

section Algebra
variable {𝕜 M : Type*} [NormedField 𝕜] [IsAlgClosed 𝕜] [LieRing M] [LieAlgebra ℝ M]
    [LieAlgebra 𝕜 M] [FiniteDimensional 𝕜 M] [Algebra ℝ 𝕜] [ContinuousSMul ℝ 𝕜]
    [FiniteDimensional ℝ 𝕜] [IsScalarTower ℝ 𝕜 M]
    {L G : Type*} [LieRing L] [LieAlgebra ℝ L] [Group G] [TopologicalSpace G]
    [LieModule.IsNilpotent L L] [TopologicalSpace L] [IsTopologicalAddGroup L]
    [ContinuousSMul ℝ L] [T2Space L] [FiniteDimensional ℝ L]

/-- A version of the spectral criterion using the algebraic conjugacy
relation instead of an assumption about convergence on unstable vectors. -/
theorem abelian_model_of_intertwining (ι : L →ₗ⁅ℝ⁆ M) (hi : Function.Injective ι)
    (A : End 𝕜 M) (hA : ∀ x y, A ⁅x, y⁆ = ⁅A x, A y⁆)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hspec : ∀ α : 𝕜, A.HasEigenvalue α → ‖α‖ = r ∨ 1 < ‖α‖)
    (Λ : Subgroup G) (hd : IsDiscrete (Λ : Set G)) (T : G ≃* G)
    (hT : ∀ x ∈ Λ, T x ∈ Λ)
    (log : G ≃ₜ L)
    (hmul : ∀ x y, log (x * y) - log x - log y ∈ lowerCentralSeries ℝ L L 1)
    (hcomm : ∀ x y, Commute x y → ⁅log x, log y⁆ = (0 : L))
    (hcompact : ∃ K : Set G, IsCompact K ∧ ∀ x, ∃ u ∈ K, ∃ b ∈ Λ, u * b = x)
    (hAT : ∀ x, A (ι (log (T x))) = ι (log x)) : IsLieAbelian L := by
  obtain ⟨hinj, hfix⟩ := no_kernel_or_fixed_of_single_modulus A hr hr' hspec
  have h1 := log_one_of_intertwining ι.toLinearMap hi A hfix log T hAT
  exact abelian_model_of_single_modulus ι A hA hr hr' hspec Λ hd T hT
    log log.surjective log.continuous hmul hcomm hcompact
    (unstable_contraction_of_intertwining ι.toLinearMap hi A hinj log h1 T hAT)

variable {X E : Type} [MetricSpace X] [CompactSpace X] [Nonempty X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] {f : X → X}
    {S : Type*} [Group S] [MetricSpace S] [IsIsometricSMul S S]
    [MeasurableSpace S] [OpensMeasurableSpace S]

/-- The model comparison and algebraic conjugacy give a common stable
modulus and commutativity. The contraction input of the earlier theorem
is now a consequence, including on generalized eigenspaces. -/
theorem abelian_model_of_eq11_intertwining
    (C : Cocycle f E) (h : C.Equation11)
    (ι : L →ₗ⁅ℝ⁆ M) (hi : Function.Injective ι)
    (A : End 𝕜 M) (hA : ∀ x y, A ⁅x, y⁆ = ⁅A x, A y⁆)
    {d : ℕ} (σ : Fin d → 𝕜) (hσ : ∀ i, 0 < ‖σ i‖)
    (hspec : ∀ α : 𝕜, A.HasEigenvalue α → (∃ i, σ i = α) ∨ 1 < ‖α‖)
    {a : ℝ} (cmp : ModelComparison S C.Ks (fun i => Real.log ‖σ i‖⁻¹) a)
    (Λ : Subgroup G) (hd : IsDiscrete (Λ : Set G)) (T : G ≃* G)
    (hT : ∀ x ∈ Λ, T x ∈ Λ)
    (log : G ≃ₜ L)
    (hmul : ∀ x y, log (x * y) - log x - log y ∈ lowerCentralSeries ℝ L L 1)
    (hcomm : ∀ x y, Commute x y → ⁅log x, log y⁆ = (0 : L))
    (hcompact : ∃ K : Set G, IsCompact K ∧ ∀ x, ∃ u ∈ K, ∃ b ∈ Λ, u * b = x)
    (hAT : ∀ x, A (ι (log (T x))) = ι (log x)) :
    (∀ i, ‖σ i‖ = Real.exp (-a)) ∧ IsLieAbelian L := by
  obtain ⟨hr, hr', heq⟩ := model_modulus_of_eq11 C h cmp (fun i => ‖σ i‖) hσ (fun _ => rfl)
  refine ⟨heq, abelian_model_of_intertwining ι hi A hA hr hr' ?_ Λ hd T hT
    log hmul hcomm hcompact hAT⟩
  intro α hα
  rcases hspec α hα with ⟨i, rfl⟩ | hu
  · exact Or.inl (heq i)
  · exact Or.inr hu

end Algebra
end OneSided
