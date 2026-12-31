module

public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.DiscreteSubset
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Logarithmic coordinates after abelianity

The original logarithm is a homeomorphism of spaces. Before the spectral
argument we only know its additive law modulo the derived Lie algebra.
Once that algebra vanishes we obtain a topological group isomorphism.
Continuity then makes every conjugated group automorphism real-linear,
including the automorphism parts of all affine deck transformations.
-/

@[expose] public section

noncomputable section

namespace OneSided

/-- A global logarithm with its exact product law. The additive coordinates
need not carry a chosen norm or a preferred basis. -/
structure VectorLog (G V : Type*) [Group G] [TopologicalSpace G]
    [AddCommGroup V] [TopologicalSpace V] where
  log : G ≃ₜ V
  map_mul : ∀ x y, log (x * y) = log x + log y

namespace VectorLog

variable {G : Type*} [Group G] [TopologicalSpace G]

section Derived
open LieModule
variable {V : Type*} [LieRing V] [LieAlgebra ℝ V] [TopologicalSpace V]

/-- The logarithm need only be additive modulo the derived algebra. -/
def of_isLieAbelian (log : G ≃ₜ V)
    (hmul : ∀ x y, log (x * y) - log x - log y ∈ lowerCentralSeries ℝ V V 1)
    (h : IsLieAbelian V) : VectorLog G V where
  log := log
  map_mul x y := by
    have hp := hmul x y
    rw [(trivial_iff_lower_central_eq_bot ℝ V V).mp h, LieSubmodule.mem_bot,
      sub_eq_zero, sub_eq_iff_eq_add, add_comm] at hp
    exact hp

end Derived

variable {V : Type*} [AddCommGroup V] [TopologicalSpace V] (D : VectorLog G V)

@[simp] theorem map_one : D.log 1 = 0 := by
  have h := D.map_mul 1 1
  rw [one_mul, eq_comm] at h
  exact add_right_cancel (h.trans (zero_add _).symm)

theorem map_inv (x : G) : D.log x⁻¹ = -D.log x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← D.map_mul, inv_mul_cancel, D.map_one]

@[simp] theorem exp_zero : D.log.symm 0 = 1 :=
  D.log.injective (by rw [Homeomorph.apply_symm_apply, D.map_one])

theorem exp_add (v w : V) : D.log.symm (v + w) = D.log.symm v * D.log.symm w :=
  D.log.injective (by rw [D.map_mul, Homeomorph.apply_symm_apply,
    Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply])

/-- The exponential now identifies the vector group with the original group. -/
def exp : Multiplicative V ≃ₜ* G :=
  ContinuousMulEquiv.mk' ((Homeomorph.ofAdd (X := V)).symm.trans D.log.symm)
    (fun v w => D.exp_add v.toAdd w.toAdd)

@[simp] theorem exp_ofAdd (v : V) : D.exp (Multiplicative.ofAdd v) = D.log.symm v := rfl

include D in
theorem commute (x y : G) : Commute x y := by
  show x * y = y * x
  apply D.log.injective
  rw [D.map_mul, D.map_mul, add_comm]

/-- The translation subgroup in vector coordinates. -/
def lattice (Λ : Subgroup G) : Submodule ℤ V :=
  AddSubgroup.toIntSubmodule {
    carrier := D.log '' (Λ : Set G)
    zero_mem' := ⟨1, Λ.one_mem, D.map_one⟩
    add_mem' := by
      rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      exact ⟨x * y, Λ.mul_mem hx hy, D.map_mul x y⟩
    neg_mem' := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x⁻¹, Λ.inv_mem hx, D.map_inv x⟩ }

theorem mem_lattice (Λ : Subgroup G) {v : V} :
    v ∈ D.lattice Λ ↔ ∃ x ∈ Λ, D.log x = v := Iff.rfl

@[simp] theorem log_mem_lattice (Λ : Subgroup G) (x : G) : D.log x ∈ D.lattice Λ ↔ x ∈ Λ := by
  rw [D.mem_lattice]
  exact ⟨fun ⟨y, hy, he⟩ => D.log.injective he ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩

theorem discreteTopology (Λ : Subgroup G) (hd : IsDiscrete (Λ : Set G)) :
    DiscreteTopology (D.lattice Λ) :=
  isDiscrete_iff_discreteTopology.mp (hd.image D.log.isInducing)

/-- Compact representatives transport through the logarithm. -/
theorem compact_reps (Λ : Subgroup G)
    (hc : ∃ K : Set G, IsCompact K ∧ ∀ x, ∃ u ∈ K, ∃ b ∈ Λ, u * b = x) :
    ∃ K : Set V, IsCompact K ∧ ∀ v, ∃ u ∈ K, ∃ b ∈ D.lattice Λ, u + b = v := by
  obtain ⟨K, hK, hcov⟩ := hc
  refine ⟨D.log '' K, hK.image D.log.continuous, ?_⟩
  intro v
  obtain ⟨x, rfl⟩ := D.log.surjective v
  obtain ⟨u, hu, b, hb, rfl⟩ := hcov x
  exact ⟨D.log u, ⟨u, hu, rfl⟩, D.log b, (D.log_mem_lattice Λ b).mpr hb, (D.map_mul u b).symm⟩

/-- Compactness of the translation quotient does not require discreteness. -/
theorem compactSpace (Λ : Subgroup G)
    (hc : ∃ K : Set G, IsCompact K ∧ ∀ x, ∃ u ∈ K, ∃ b ∈ Λ, u * b = x) :
    CompactSpace (V ⧸ D.lattice Λ) := by
  obtain ⟨K, hK, hcov⟩ := D.compact_reps Λ hc
  have he : (D.lattice Λ).mkQ '' K = Set.univ := by
    apply Set.eq_univ_of_forall
    intro q
    obtain ⟨v, rfl⟩ := (D.lattice Λ).mkQ_surjective q
    obtain ⟨u, hu, b, hb, rfl⟩ := hcov v
    refine ⟨u, hu, ?_⟩
    rw [map_add, Submodule.mkQ_apply _ b, (Submodule.Quotient.mk_eq_zero _).mpr hb, add_zero]
  exact ⟨he ▸ hK.image (D.lattice Λ).continuous_mkQ⟩

section Coordinates
variable [Module ℝ V]

/-- Change the coordinates without assuming a norm on the initial Lie algebra. -/
def trans {W : Type*} [AddCommGroup W] [TopologicalSpace W] [Module ℝ W]
    (e : V ≃L[ℝ] W) : VectorLog G W where
  log := D.log.trans e.toHomeomorph
  map_mul x y := by
    change e (D.log (x * y)) = e (D.log x) + e (D.log y)
    rw [D.map_mul, map_add]

variable [ContinuousSMul ℝ V] [T2Space V]

/-- Conjugate a continuous group automorphism by the logarithm. The proof
of linearity uses continuity of the additive map, with no smoothness input. -/
def linear (A : G ≃ₜ* G) : V ≃L[ℝ] V :=
  let e := (D.log.symm.trans A.toHomeomorph).trans D.log
  let a : V ≃+ V := {
    toEquiv := e.toEquiv
    map_add' := by
      intro x y
      change D.log (A (D.log.symm (x + y))) = D.log (A (D.log.symm x)) + D.log (A (D.log.symm y))
      rw [D.exp_add, _root_.map_mul, D.map_mul] }
  a.toRealLinearEquiv e.continuous e.symm.continuous

theorem linear_apply (A : G ≃ₜ* G) (v : V) :
    D.linear A v = D.log (A (D.log.symm v)) := rfl

@[simp] theorem linear_log (A : G ≃ₜ* G) (x : G) :
    D.linear A (D.log x) = D.log (A x) := by
  rw [D.linear_apply, Homeomorph.symm_apply_apply]

theorem linear_symm (A : G ≃ₜ* G) : (D.linear A).symm = D.linear A.symm := by
  ext v
  obtain ⟨x, rfl⟩ := D.log.surjective v
  apply (D.linear A).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, D.linear_log, D.linear_log,
    ContinuousMulEquiv.apply_symm_apply]

/-- An actual affine equivalence, acting by a translation after the linear part. -/
def affine (a : G) (A : G ≃ₜ* G) : V ≃ᵃ[ℝ] V :=
  (D.linear A).toLinearEquiv.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ V (D.log a))

theorem affine_apply (a : G) (A : G ≃ₜ* G) (v : V) :
    D.affine a A v = D.log a + D.linear A v := rfl

@[simp] theorem affine_log (a : G) (A : G ≃ₜ* G) (x : G) :
    D.affine a A (D.log x) = D.log (a * A x) := by
  rw [D.affine_apply, D.linear_log, D.map_mul]

@[simp] theorem affine_linear (a : G) (A : G ≃ₜ* G) :
    (D.affine a A).linear = (D.linear A).toLinearEquiv := by
  ext v
  rfl

/-- Preservation of the lattice is equivalent in the two coordinate systems. -/
theorem linear_mem_iff (Λ : Subgroup G) (A : G ≃ₜ* G)
    (hA : ∀ x, A x ∈ Λ ↔ x ∈ Λ) (v : V) :
    D.linear A v ∈ D.lattice Λ ↔ v ∈ D.lattice Λ := by
  obtain ⟨x, rfl⟩ := D.log.surjective v
  rw [D.linear_log, D.log_mem_lattice, D.log_mem_lattice, hA]

variable [IsTopologicalAddGroup V] [FiniteDimensional ℝ V]

/-- A compact set of representatives forces the translations to span. -/
theorem span_top (Λ : Subgroup G)
    (hc : ∃ K : Set G, IsCompact K ∧ ∀ x, ∃ u ∈ K, ∃ b ∈ Λ, u * b = x) :
    Submodule.span ℝ (D.lattice Λ : Set V) = ⊤ := by
  obtain ⟨K, hK, hcov⟩ := D.compact_reps Λ hc
  apply top_unique
  intro x _
  by_contra hx
  obtain ⟨f, hfx, hker⟩ := Submodule.exists_le_ker_of_notMem hx
  obtain ⟨B, hB⟩ := (hK.image f.continuous_of_finiteDimensional).bddAbove
  obtain ⟨u, hu, b, hb, he⟩ := hcov (((B + 1) / f x) • x)
  have fb : f b = 0 := hker (Submodule.subset_span hb)
  have he' := congrArg f he
  rw [map_add, fb, add_zero, map_smul, smul_eq_mul, div_mul_cancel₀ _ hfx] at he'
  exact (lt_add_one B).not_ge (he'.symm.trans_le (hB ⟨u, hu, rfl⟩))

/-- Ordinary Euclidean coordinates, retaining the dimension of the Lie algebra. -/
def coordinates : VectorLog G (Fin (Module.finrank ℝ V) → ℝ) :=
  D.trans (Module.finBasis ℝ V).equivFunL

end Coordinates
end VectorLog
end OneSided
