module

public import OneSided.VectorModel
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Topology.Instances.AddCircle.Real

/-!
# From a discrete cocompact subgroup to an ordinary torus

After an arbitrary Euclidean chart, we choose a basis of the actual
translation lattice. The corresponding real coordinates identify all
lattice points with integer vectors, and the original translation
quotient with the product of unit additive circles.
-/

@[expose] public section

noncomputable section
namespace OneSided.VectorLog

variable {G : Type*} [Group G] [TopologicalSpace G]

section Normed
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (D : VectorLog G E) (Λ : Subgroup G) [DiscreteTopology (D.lattice Λ)]

theorem isZLattice
    (hc : ∃ K : Set G, IsCompact K ∧ ∀ x, ∃ u ∈ K, ∃ b ∈ Λ, u * b = x) :
    IsZLattice ℝ (D.lattice Λ) :=
  ⟨D.span_top Λ hc⟩

theorem lattice_rank
    (hc : ∃ K : Set G, IsCompact K ∧ ∀ x, ∃ u ∈ K, ∃ b ∈ Λ, u * b = x) :
    Module.finrank ℤ (D.lattice Λ) = Module.finrank ℝ E := by
  let := D.isZLattice Λ hc
  exact ZLattice.rank ℝ _

end Normed

variable {V : Type*} [AddCommGroup V] [TopologicalSpace V] [Module ℝ V]
    [ContinuousSMul ℝ V] [T2Space V] [IsTopologicalAddGroup V] [FiniteDimensional ℝ V]
    (D : VectorLog G V) (Λ : Subgroup G)

/-- A real change of basis in which the translation lattice is exactly
the integer lattice. Neither its rank nor a lattice basis is an input. -/
theorem exists_standard_coordinates (hd : IsDiscrete (Λ : Set G))
    (hc : ∃ K : Set G, IsCompact K ∧ ∀ x, ∃ u ∈ K, ∃ b ∈ Λ, u * b = x) :
    ∃ e : V ≃L[ℝ] (Fin (Module.finrank ℝ V) → ℝ),
      ∀ v, v ∈ D.lattice Λ ↔ ∀ i, ∃ z : ℤ, (z : ℝ) = e v i := by
  let E := (Module.finBasis ℝ V).equivFunL
  let S := D.coordinates.lattice Λ
  let : DiscreteTopology S := D.coordinates.discreteTopology Λ hd
  let : IsZLattice ℝ S := D.coordinates.isZLattice Λ hc
  let b := IsZLattice.basis S
  let B := b.ofZLatticeBasis ℝ
  refine ⟨E.trans B.equivFunL, ?_⟩
  intro v
  have h : v ∈ D.lattice Λ ↔ E v ∈ S := by
    obtain ⟨x, rfl⟩ := D.log.surjective v
    change D.log x ∈ D.lattice Λ ↔ D.coordinates.log x ∈ D.coordinates.lattice Λ
    rw [D.log_mem_lattice, D.coordinates.log_mem_lattice]
  exact h.trans ((show E v ∈ S ↔ E v ∈ Submodule.span ℤ (Set.range B) by
    rw [show Submodule.span ℤ (Set.range B) = S from b.ofZLatticeBasis_span ℝ]).trans
      (B.mem_span_iff_repr_mem ℤ (E v)))

/-- Identify the quotient group with a product of circles in the very same
linear coordinates that send the lattice onto the integer vectors. -/
theorem exists_torus_equiv (hd : IsDiscrete (Λ : Set G))
    (hc : ∃ K : Set G, IsCompact K ∧ ∀ x, ∃ u ∈ K, ∃ b ∈ Λ, u * b = x) :
    ∃ (e : V ≃L[ℝ] (Fin (Module.finrank ℝ V) → ℝ))
      (q : (V ⧸ D.lattice Λ) ≃ₜ+ UnitAddTorus (Fin (Module.finrank ℝ V))),
      (∀ v, v ∈ D.lattice Λ ↔ ∀ i, ∃ z : ℤ, (z : ℝ) = e v i) ∧
      (∀ v i, q ((D.lattice Λ).mkQ v) i = (e v i : UnitAddCircle)) := by
  obtain ⟨e, he⟩ := D.exists_standard_coordinates Λ hd hc
  let L := D.lattice Λ
  let : CompactSpace (V ⧸ L) := D.compactSpace Λ hc
  let f : V →+ UnitAddTorus (Fin (Module.finrank ℝ V)) := {
    toFun v i := ↑(e v i)
    map_zero' := by funext i; simp only [map_zero, Pi.zero_apply, AddCircle.coe_zero]
    map_add' x y := by funext i; simp only [map_add, Pi.add_apply, AddCircle.coe_add] }
  have hker (v : V) : f v = 0 ↔ v ∈ L := by
    rw [show L = D.lattice Λ from rfl, he, funext_iff]
    apply forall_congr'
    intro i
    change (e v i : UnitAddCircle) = 0 ↔ _
    rw [AddCircle.coe_eq_zero_iff]
    simp only [zsmul_eq_mul, mul_one]
  let g := L.liftQ f.toIntLinearMap (fun v hv => (hker v).mpr hv)
  have hbij : Function.Bijective g := by
    constructor
    · intro x y hxy
      obtain ⟨u, rfl⟩ := L.mkQ_surjective x
      obtain ⟨v, rfl⟩ := L.mkQ_surjective y
      change f u = f v at hxy
      exact (Submodule.Quotient.eq L).mpr ((hker _).mp (by rw [map_sub, hxy, sub_self]))
    · intro z
      choose u hu using fun i => QuotientAddGroup.mk_surjective (z i)
      refine ⟨L.mkQ (e.symm u), ?_⟩
      change f (e.symm u) = z
      funext i
      change (e (e.symm u) i : UnitAddCircle) = z i
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact hu i
  have hg : Continuous g := by
    apply L.isQuotientMap_mkQ.continuous_iff.mpr
    exact continuous_pi fun i => (AddCircle.continuous_mk' (1 : ℝ)).comp
      ((continuous_apply i).comp e.continuous)
  let H := (Equiv.ofBijective g hbij).toHomeomorphOfContinuousClosed hg hg.isClosedMap
  exact ⟨e, ContinuousAddEquiv.mk' H (fun x y => map_add g x y), he, fun _ _ => rfl⟩

end OneSided.VectorLog
