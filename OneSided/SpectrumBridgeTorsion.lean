module

public import OneSided.VectorModelNormalizer

/-!
# Finite conjugacy classes of torsion elements in a finite lattice extension

The affine action constructed from the lattice need not yet be free or
faithful. Finite cyclic subgroups have fixed points, and conjugating a
fixed point into a compact set leaves only finitely many possibilities
for the elements. Both steps precede any use of torsion freeness.
-/

@[expose] public section
open Function Set
namespace OneSided.MalcevLattice
open LogCoordinates

variable {G Γ W : Type*} [Group Γ] [Group G] [TopologicalSpace G]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [Group.IsNilpotent G] (P : GroupChart W G)

include P in
theorem finite_order_fixed (ρ : Γ → G → G) (C : Γ → G ≃ₜ* G)
    (hm : ∀ g k x, ρ (g*k) x = ρ g (ρ k x))
    (ho : ∀ x, ρ 1 x = x)
    (ha : ∀ g x y, ρ g (x*y) = ρ g x * C g y)
    (g : Γ) (hg : IsOfFinOrder g) :
    ∃ x, ρ g x = x := by
  let H := Subgroup.zpowers g
  have : Finite H := hg.finite_zpowers
  obtain ⟨x,hx⟩ := affine_fixed (N := (⊥ : Subgroup H)) P (fun a : H => ρ a.val)
    (fun a : H => C a.val) (fun a b => hm a.val b.val)
    (fun m => by rw [Subgroup.mem_bot.mp m.property,Subgroup.coe_one]; exact ho)
    (fun a => ha a.val)
  exact ⟨x,hx ⟨g,Subgroup.mem_zpowers g⟩⟩

variable [IsTopologicalGroup G] {N : Subgroup Γ} [N.Normal] [N.FiniteIndex]
    (D : MalcevLattice N G)


theorem finite_torsion_classes (D : MalcevLattice N G) (P : GroupChart W G) :
    (ConjClasses.mk '' {a : Γ | IsOfFinOrder a}).Finite := by
  obtain ⟨a,ha,hc⟩ := D.exact_offsets P
  let ρ (g : Γ) (x : G) := a g * D.linear a g x
  have hm (g k x) : ρ (g*k) x = ρ g (ρ k x) := D.action_law hc g k x
  have ho (x) : ρ 1 x = x := by
    unfold ρ
    rw [D.at_element,D.α_one,D.at_one hc,mul_one]
  have hl (g x y) : ρ g (x*y) = ρ g x * D.linear a g y := by
    unfold ρ
    rw [map_mul,mul_assoc]
  obtain ⟨K,hK,hk⟩ := D.compact
  let U (b : G ≃ₜ G) := (fun x : G => x * (b x)⁻¹) '' K
  have hu (b : G ≃ₜ G) : IsCompact (U b) := hK.image (continuous_id.mul b.continuous.inv)
  have hf := (D.finite_linear ha).biUnion (fun b _ => D.offsets_proper ha (U b) (hu b))
  apply (hf.image ConjClasses.mk).subset
  rintro _ ⟨g,hg,rfl⟩
  obtain ⟨y,hy⟩ := finite_order_fixed P ρ (D.linear a) hm ho hl g hg
  obtain ⟨n,x,hx,hn⟩ := hk y
  have hx' : ρ n.val x = y := by
    unfold ρ
    rw [D.at_element,D.α_sub,D.at_sub ha hc,inv_mul_cancel_right,hn]
  let t := n.val⁻¹ * g * n.val
  have ht : ρ t x = x := by
    unfold t
    rw [hm,hm,hx',hy,← hx',← hm,inv_mul_cancel,ho]
  refine ⟨t,mem_iUnion₂.mpr ⟨(D.linear a t).toHomeomorph,⟨t,rfl⟩,x,hx,?_⟩,
    ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨n.val,?_⟩)⟩
  · change x * (D.linear a t x)⁻¹ = a t
    exact (eq_mul_inv_iff_mul_eq.mpr ht).symm
  · unfold t
    group

end OneSided.MalcevLattice
