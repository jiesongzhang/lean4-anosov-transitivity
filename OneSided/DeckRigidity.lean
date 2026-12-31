module

public import OneSided.LatticeMatching
public import OneSided.VectorModelNormalizer

/-!
# Every deck transformation becomes affine

After identifying the finite-index translations, a deck transformation
is the extension of its conjugation action times a periodic right shift.
Only finitely many shifts occur up to left translations. Their oscillations
therefore have compact range, while the dynamics transports the
oscillations by the hyperbolic automorphism. This forces constancy.
-/

@[expose] public section
noncomputable section
open Function Set
open scoped Pointwise
namespace OneSided.MalcevLattice

variable {Γ G X : Type*} [Group Γ] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [TopologicalSpace X] [MulAction Γ X] [ContinuousConstSMul Γ X]
    {N : Subgroup Γ} [N.Normal] (D : MalcevLattice N G) (T : X ≃ₜ G)
    (tr : ∀ g : N, ∀ x, T (g.val • x) = D.i g * T x)

def shiftAt (g : Γ) (y : G) : G := (D.α g y)⁻¹ * T (g • T.symm y)

theorem continuous_shift (g : Γ) : Continuous (D.shiftAt T g) :=
  (D.α g).continuous.inv.mul (T.continuous.comp (T.symm.continuous.const_smul g))

include tr

omit [ContinuousConstSMul Γ X] [IsTopologicalGroup G] in
theorem shift_lattice (g : Γ) (n : N) (y : G) :
    D.shiftAt T g (D.i n * y) = D.shiftAt T g y := by
  let m := MulAut.conjNormal g n
  have e : g * n.val = m.val * g := by
    change g * n.val = (g * n.val * g⁻¹) * g
    rw [inv_mul_cancel_right]
  have ue : T.symm (D.i n * y) = n.val • T.symm y := by
    apply T.injective
    rw [tr,T.apply_symm_apply,T.apply_symm_apply]
  rw [shiftAt,ue,← mul_smul,e,mul_smul,tr,map_mul,D.α_i,mul_inv_rev,mul_assoc,
    inv_mul_cancel_left]
  rfl

omit [ContinuousConstSMul Γ X] in
theorem shift_coset (g : Γ) (n : N) (y : G) :
    D.shiftAt T (n.val * g) y = D.i n * D.shiftAt T g y := by
  rw [shiftAt,shiftAt,D.α_mul,D.α_sub,mul_smul,tr]
  group

variable [N.FiniteIndex]

theorem compact_differences : ∃ K : Set G, IsCompact K ∧
    ∀ g y z, (D.shiftAt T g y)⁻¹ * D.shiftAt T g z ∈ K := by
  obtain ⟨S,hS,hs⟩ := D.compact
  let V (q : Γ ⧸ N) := D.shiftAt T (rep N q) '' S
  let B := ⋃ q, V q
  have hc : IsCompact B := isCompact_iUnion (fun q => hS.image (D.continuous_shift T (rep N q)))
  have hb (q) (y : G) : D.shiftAt T (rep N q) y ∈ B := by
    obtain ⟨k,z,hz,rfl⟩ := hs y
    exact mem_iUnion.mpr ⟨q,z,hz,(D.shift_lattice T tr _ k z).symm⟩
  refine ⟨B⁻¹ * B,hc.inv.mul hc,fun g y z => ?_⟩
  let q := QuotientGroup.mk' N g
  obtain ⟨n,hn⟩ := cosets (show QuotientGroup.mk' N g = QuotientGroup.mk' N (rep N q)
    from (rep_eq _).symm)
  rw [hn,D.shift_coset T tr,D.shift_coset T tr,mul_inv_rev,mul_assoc,inv_mul_cancel_left]
  exact Set.mul_mem_mul (Set.inv_mem_inv.mpr (hb _ _)) (hb _ _)

omit [N.Normal] [N.FiniteIndex] [ContinuousConstSMul Γ X] [IsTopologicalGroup G] in
theorem offsets_at_one : D.Offsets (fun g => T (g • T.symm 1)) := by
  intro n g
  dsimp only
  rw [mul_smul,tr]

variable (θ : Γ ≃* Γ) (hθ : ∀ g, θ g ∈ N ↔ g ∈ N) {F : X ≃ₜ X}
    (ht : Semiconj T F (D.prolong θ hθ)) (hf : ∀ g x, F (g • x) = θ g • F x)

omit tr [N.FiniteIndex] [ContinuousConstSMul Γ X] [IsTopologicalGroup G] in
include ht hf in
theorem shift_step (g : Γ) (y : G) :
    D.prolong θ hθ (D.shiftAt T g y) = D.shiftAt T (θ g) (D.prolong θ hθ y) := by
  have hi : T.symm (D.prolong θ hθ y) = F (T.symm y) := by
    apply T.injective
    rw [T.apply_symm_apply,ht,T.apply_symm_apply]
  rw [shiftAt,shiftAt,map_mul,map_inv,D.prolong_α,← ht,hf,hi]

include ht hf in
theorem affine_deck (hex : NoCompactOrbit (D.prolong θ hθ)) :
    ∃ a : Γ → G, D.Offsets a ∧ ∀ (g : Γ) (x : X),
      T (g • x) = a g * D.linear a g (T x) := by
  obtain ⟨K,hK,hk⟩ := D.compact_differences T tr
  let L := D.prolong θ hθ
  have eq (g : Γ) (y : G) : D.shiftAt T g y = D.shiftAt T g 1 := by
    let v (z : G) (i : ℤ) := D.shiftAt T ((θ^i) g) ((L.toHomeomorph^i) z)
    have hv (z : G) (i : ℤ) : L (v z i) = v z (i+1) := by
      unfold v
      rw [add_comm i,Dynamics.homeomorph_zpow_add_apply,zpow_add,zpow_one]
      exact D.shift_step T θ hθ ht hf _ _
    let u := fun i => (v y i)⁻¹ * v 1 i
    have hu : u 0 = 1 := hex _ hK u
      (fun _ => hk _ _ _)
      (fun i => by change L ((v y i)⁻¹ * v 1 i) = _; rw [map_mul,map_inv,hv,hv])
    simp only [u,v,zpow_zero,Homeomorph.one_apply,inv_mul_eq_one] at hu
    exact hu
  refine ⟨fun g => T (g • T.symm 1),D.offsets_at_one T tr,fun g x => ?_⟩
  have h := eq g (T x)
  rw [shiftAt,shiftAt,T.symm_apply_apply,map_one,inv_one,one_mul,inv_mul_eq_iff_eq_mul] at h
  exact h.trans (D.at_element (fun g => T (g • T.symm 1)) g (T x)).symm

end OneSided.MalcevLattice
