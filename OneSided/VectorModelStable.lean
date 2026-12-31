module

public import OneSided.VectorModelSubgroup
public import OneSided.VectorModelAutomorphism
public import OneSided.AffineStable

/-!
# Canonical coordinates on the contracted subgroup

Convergence to the identity under the group automorphism is precisely
convergence to zero under its linear representative. This identifies
the genuine stable subgroup with a finite-dimensional vector space and
constructs the Euclidean chart there.
-/

@[expose] public section
noncomputable section

open Function Module Filter Topology
namespace OneSided
variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The subgroup contracted by the ambient automorphism. -/
def contractedGroup [IsTopologicalGroup G] (F : G ≃ₜ* G) : Subgroup G where
  carrier := {x | Tendsto (fun n : ℕ => F^[n] x) atTop (𝓝 1)}
  one_mem' := by simp [iterate_map_one]; exact tendsto_const_nhds
  mul_mem' := by
    intro x y hx hy
    change Tendsto (fun n : ℕ => F^[n] x) atTop (𝓝 1) at hx
    change Tendsto (fun n : ℕ => F^[n] y) atTop (𝓝 1) at hy
    simpa only [Set.mem_ofPred_eq, iterate_map_mul, mul_one] using hx.mul hy
  inv_mem' := by
    intro x hx
    change Tendsto (fun n : ℕ => F^[n] x) atTop (𝓝 1) at hx
    simpa only [Set.mem_ofPred_eq, iterate_map_inv, inv_one] using hx.inv

namespace ModelStable

def canonical [IsTopologicalGroup G] (F : G ≃ₜ* G) : ModelStable F (contractedGroup F) where
  incl := (contractedGroup F).subtype
  embedding := IsEmbedding.subtypeVal
  stable := by
    intro x
    exact ⟨fun ⟨s,h⟩ => h ▸ s.property, fun h => ⟨⟨x, h⟩, rfl⟩⟩

variable {S : Type*} [Group S] [TopologicalSpace S] {F : G ≃ₜ* G} (I : ModelStable F S)

theorem map_iff (x : G) : F x ∈ Set.range I.incl ↔ x ∈ Set.range I.incl := by
  rw [I.stable, I.stable]
  exact tendsto_add_atTop_iff_nat 1 (f := fun n : ℕ => F^[n] x)

/-- The stable automorphism is the restriction of the ambient one. -/
theorem exists_action : ∃ A : S ≃* S, Semiconj I.incl A F := by
  choose a ha using fun s : S => (I.map_iff (I.incl s)).mpr ⟨s, rfl⟩
  let b : S →* S :=
    { toFun := a
      map_one' := I.embedding.injective (by rw [ha, map_one, map_one])
      map_mul' := fun x y => I.embedding.injective
        (by rw [ha, map_mul I.incl, map_mul F, map_mul I.incl, ha, ha]) }
  have hb : Bijective b := by
    constructor
    · intro x y h
      change a x = a y at h
      exact I.embedding.injective (F.injective (by rw [← ha, ← ha, h]))
    · intro y
      obtain ⟨x, hx⟩ := (I.map_iff (F.symm (I.incl y))).mp (by
        rw [F.apply_symm_apply]
        exact ⟨y, rfl⟩)
      refine ⟨x, I.embedding.injective ?_⟩
      change I.incl (a x) = _
      rw [ha, hx, F.apply_symm_apply]
  exact ⟨MulEquiv.ofBijective b hb, ha⟩

end ModelStable

namespace ExponentialChart

variable {L S : Type*} [LieRing L] [LieAlgebra ℝ L] [TopologicalSpace L]
    [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L] [FiniteDimensional ℝ L]
    [Group S] [TopologicalSpace S] (E : ExponentialChart G L)

def contracted (F : G ≃ₜ* G) : Submodule ℝ L :=
  let B : End ℝ L := (E.linear F).toLinearEquiv.toLinearMap
  { carrier := {x | Tendsto (fun n : ℕ => (B^n) x) atTop (𝓝 0)}
    zero_mem' := by simp
    add_mem' := by
      intro x y hx hy
      change Tendsto (fun n : ℕ => (B^n) x) atTop (𝓝 0) at hx
      change Tendsto (fun n : ℕ => (B^n) y) atTop (𝓝 0) at hy
      simpa only [Set.mem_ofPred_eq, map_add, zero_add] using hx.add hy
    smul_mem' := by
      intro c x hx
      change Tendsto (fun n : ℕ => (B^n) x) atTop (𝓝 0) at hx
      simpa only [Set.mem_ofPred_eq, map_smul, smul_zero] using hx.const_smul c }

variable {F : G ≃ₜ* G} (I : ModelStable F S)

theorem log_mem (x : G) : E.log x ∈ E.contracted F ↔ x ∈ Set.range I.incl := by
  let B : End ℝ L := (E.linear F).toLinearEquiv.toLinearMap
  have h : Semiconj E.log F B := fun y => (E.linear_log F y).symm
  change Tendsto (fun n : ℕ => (B^n) (E.log x)) atTop (𝓝 0) ↔ _
  rw [I.stable, E.log.isInducing.tendsto_nhds_iff, E.log_one]
  simp only [pow_apply_eq_iterate, comp_def, h.iterate_right _ _]

/-- The logarithm of the subgroup, with its correct codomain. -/
def contractedLog : S ≃ₜ E.contracted F :=
  let k (s : S) : E.contracted F := ⟨E.log (I.incl s), (E.log_mem I _).mpr ⟨s,rfl⟩⟩
  have hk : IsEmbedding k := (E.log.isEmbedding.comp I.embedding).codRestrict _ _
  have h : Surjective k := by
    intro v
    have hv := v.property
    rw [← E.log.apply_symm_apply v.val, E.log_mem I] at hv
    obtain ⟨s, hs⟩ := hv
    refine ⟨s, Subtype.ext ?_⟩
    change E.log (I.incl s) = _
    rw [hs, Homeomorph.apply_symm_apply]
  (Equiv.ofBijective k ⟨hk.injective,h⟩).toHomeomorphOfIsInducing hk.isInducing

theorem contractedLog_apply (x : S) :
    (E.contractedLog I x).val = E.log (I.incl x) := rfl

/-- Exponential coordinates on any topologically embedded copy of the
contracting subgroup. The dimension is determined by the ambient operator. -/
def stableSlice : E.Slice I.incl (Fin (finrank ℝ (E.contracted F)) → ℝ) :=
  let e := (finBasis ℝ (E.contracted F)).equivFunL
  { Exp := e.symm.toHomeomorph.trans (E.contractedLog I).symm
    j := (E.contracted F).subtype.comp e.symm.toLinearEquiv.toLinearMap
    inj := I.embedding.injective
    log_exp := by
      intro v
      change E.log (I.incl ((E.contractedLog I).symm (e.symm v))) = (e.symm v).val
      rw [← E.contractedLog_apply, Homeomorph.apply_symm_apply] }

end ExponentialChart
end OneSided
