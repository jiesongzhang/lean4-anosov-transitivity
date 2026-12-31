module

public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.DiscreteSubset

/-!
# The translation subgroup in a compact affine model

The hypothesis here is an affine presentation on a connected group cover,
with finite linear holonomy. The covering may be the projection composed
with a topological conjugacy. Its translation subgroup is constructed
internally. Compact representatives, discreteness and freeness are proved.
-/

@[expose] public section
noncomputable section
open Function Set Topology
namespace OneSided

variable {G X Γ : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [Group Γ]

/-- The affine data in the algebraic-model input of Section 8. No condition
on the rank, discreteness or covolume of the translation subgroup occurs. -/
structure AffineCover (f : X ≃ₜ X) (G Γ : Type*) [Group G] [TopologicalSpace G] [Group Γ] where
  p : G → X
  covering : IsCoveringMap p
  onto : Surjective p
  a : Γ → G
  B : Γ → G ≃ₜ* G
  mul : ∀ g h x, a (g * h) * B (g * h) x = a g * B g (a h * B h x)
  effective : ∀ g, (∀ x, a g * B g x = x) → g = 1
  fibres : ∀ x y, p x = p y ↔ ∃ g, a g * B g y = x
  finite : (range (fun g => (B g).toHomeomorph)).Finite
  L : G ≃ₜ* G
  intertwine : ∀ x, p (L x) = f (p x)

namespace AffineCover
variable {f : X ≃ₜ X} (D : AffineCover f G Γ)

def act (g : Γ) (x : G) := D.a g * D.B g x

theorem mul_act (g h : Γ) (x : G) : D.act (g * h) x = D.act g (D.act h x) := D.mul g h x

theorem one_act (x : G) : D.act 1 x = x := by
  have h := D.mul_act 1 1 x
  rw [one_mul] at h
  exact ((D.B 1).injective (mul_left_cancel h)).symm

theorem offset_mul (g h : Γ) : D.a (g * h) = D.a g * D.B g (D.a h) := by
  simpa only [map_one, mul_one] using D.mul g h 1

theorem part_mul (g h : Γ) (x : G) : D.B (g * h) x = D.B g (D.B h x) := by
  have hh := D.mul g h x
  rw [D.offset_mul,map_mul,← mul_assoc] at hh
  exact mul_left_cancel hh

/-- The homomorphism taking the linear part of each deck transformation. -/
def hol : Γ →* (G ≃ₜ G) := MonoidHom.mk' (fun g => (D.B g).toHomeomorph)
  fun g h => Homeomorph.ext (D.part_mul g h)

abbrev N : Subgroup Γ := D.hol.ker

theorem finiteIndex : D.N.FiniteIndex := by
  have : Finite D.hol.range := Set.finite_coe_iff.mpr D.finite
  infer_instance

theorem mem_N (g : Γ) : g ∈ D.N ↔ ∀ x, D.B g x = x := by
  rw [N, MonoidHom.mem_ker]
  exact ⟨fun e x => DFunLike.congr_fun e x, fun h => by apply Homeomorph.ext; exact h⟩

theorem translation (g : Γ) (hg : g ∈ D.N) (x : G) : D.act g x = D.a g * x := by
  rw [act, (D.mem_N g).mp hg]

def shift : D.N →* G := MonoidHom.mk' (fun g => D.a g.val) fun g h => by
  change D.a (g.val * h.val) = D.a g.val * D.a h.val
  rw [D.offset_mul, (D.mem_N g.val).mp g.property]

/-- The actual subgroup of translations in the group cover. -/
def lattice : Subgroup G := D.shift.range

theorem mem_lattice (x : G) : x ∈ D.lattice ↔ ∃ g ∈ D.N, D.a g = x := by
  constructor
  · rintro ⟨g,hg⟩
    exact ⟨g.val,g.property,hg⟩
  · rintro ⟨g,hg,he⟩
    exact ⟨⟨g,hg⟩,he⟩

@[simp] theorem p_act (g : Γ) (x : G) : D.p (D.act g x) = D.p x :=
  (D.fibres _ _).mpr ⟨g,rfl⟩

theorem discrete : IsDiscrete (D.lattice : Set G) := by
  have hd : IsDiscrete (D.p ⁻¹' {D.p 1}) :=
    isDiscrete_iff_discreteTopology.mpr (D.covering _).discreteTopology_fiber
  apply hd.mono
  intro b hb
  obtain ⟨g,hg,rfl⟩ := (D.mem_lattice b).mp hb
  change D.p (D.a g) = D.p 1
  simpa only [D.translation g hg,mul_one] using D.p_act g 1

variable [IsTopologicalGroup G]

theorem continuous_act (g : Γ) : Continuous (D.act g) :=
  continuous_const.mul (D.B g).toHomeomorph.continuous

variable [PreconnectedSpace G]

/-- Freeness follows from uniqueness of lifts and effectivity. -/
theorem free (g : Γ) (x : G) (h : D.act g x = x) : g = 1 := by
  have e : D.act g = id := D.covering.eq_of_comp_eq (D.continuous_act g) continuous_id
    (funext (D.p_act g)) x h
  exact D.effective g (congrFun e)

theorem cancel {g h : Γ} {x : G} (he : D.act g x = D.act h x) : g = h := by
  have e : D.act (h⁻¹ * g) x = x := by
    rw [D.mul_act,he,← D.mul_act,inv_mul_cancel,D.one_act]
  exact (inv_mul_eq_one.mp (D.free _ x e)).symm

omit [PreconnectedSpace G] [IsTopologicalGroup G] in
theorem compact_reps [LocallyCompactSpace G] [CompactSpace X] :
    ∃ K : Set G, IsCompact K ∧ ∀ x, ∃ u ∈ K, D.p u = x := by
  choose U hu hmem using (fun g : G => exists_compact_mem_nhds g)
  have hcov : univ ⊆ ⋃ g : G, D.p '' interior (U g) := by
    intro x _
    obtain ⟨g,rfl⟩ := D.onto x
    exact mem_iUnion.mpr ⟨g,g,mem_interior_iff_mem_nhds.mpr (hmem g),rfl⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover _
    (fun g => D.covering.isOpenMap (interior (U g)) isOpen_interior) hcov
  refine ⟨⋃ g ∈ s, U g, s.finite_toSet.isCompact_biUnion (fun g _ => hu g), ?_⟩
  intro x
  obtain ⟨g,hg,u,hu',he⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  exact ⟨u,mem_iUnion₂.mpr ⟨g,hg,interior_subset hu'⟩,he⟩

omit [PreconnectedSpace G] in
/-- Compact representatives on the right, as required by the Lie algebra
argument. We cover the inverse element, then invert the resulting product. -/
theorem cocompact [LocallyCompactSpace G] [CompactSpace X] :
    ∃ K : Set G, IsCompact K ∧ ∀ x, ∃ u ∈ K, ∃ b ∈ D.lattice, u * b = x := by
  obtain ⟨K,hK,hcov⟩ := D.compact_reps
  have := D.finiteIndex
  let s := surjInv (QuotientGroup.mk'_surjective D.N)
  let u (c : Γ ⧸ D.N) (x : G) := (D.act (s c) x)⁻¹
  refine ⟨⋃ c, u c '' K, isCompact_iUnion fun c => hK.image (D.continuous_act (s c)).inv, ?_⟩
  intro x
  obtain ⟨k,hk,he⟩ := hcov (D.p x⁻¹)
  obtain ⟨g,hg⟩ := (D.fibres _ _).mp he.symm
  let c := QuotientGroup.mk' D.N g
  have hc : QuotientGroup.mk' D.N (s c) = c := surjInv_eq _ _
  have hn : g * (s c)⁻¹ ∈ D.N := by
    rw [← QuotientGroup.eq_one_iff]
    change QuotientGroup.mk' D.N (g * (s c)⁻¹) = 1
    rw [map_mul,map_inv,hc]
    exact mul_inv_cancel _
  refine ⟨u c k,mem_iUnion.mpr ⟨c,k,hk,rfl⟩,(D.a (g * (s c)⁻¹))⁻¹,
    D.lattice.inv_mem ((D.mem_lattice _).mpr ⟨_,hn,rfl⟩),?_⟩
  change (D.act (s c) k)⁻¹ * _ = _
  rw [← mul_inv_rev,← D.translation _ hn,← D.mul_act,inv_mul_cancel_right]
  exact (congrArg Inv.inv hg).trans (inv_inv x)

end AffineCover
end OneSided
