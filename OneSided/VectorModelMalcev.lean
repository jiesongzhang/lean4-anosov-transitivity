module

public import OneSided.VectorModelDeck
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.Tactic.Group

/-!
# The lattice data and its extended conjugation representation

The lattice sits in a real group, with unique extensions of lattice
automorphisms. Conjugation by elements of the ambient discrete group
therefore extends to a genuine representation. On the lattice this
representation is exactly inner conjugation.
-/

@[expose] public section
noncomputable section
namespace OneSided
open Function Set

/-- Lattice and automorphism properties of a real Malcev completion. -/
structure MalcevLattice {Γ : Type*} [Group Γ] (N : Subgroup Γ)
    (G : Type*) [Group G] [TopologicalSpace G] where
  i : N →* G
  injective : Injective i
  proper : ∀ K : Set G, IsCompact K → (i ⁻¹' K).Finite
  compact : ∃ K : Set G, IsCompact K ∧ ∀ y, ∃ n, ∃ x ∈ K, i n * x = y
  extend : (N ≃* N) → G ≃ₜ* G
  extends_on : ∀ A n, extend A (i n) = i (A n)
  unique : ∀ A B : G ≃ₜ* G, (∀ n, A (i n) = B (i n)) → A = B

namespace MalcevLattice
variable {G Γ : Type*} [Group Γ] [Group G] [TopologicalSpace G]
    {N : Subgroup Γ} [N.Normal] (D : MalcevLattice N G)

def α (g : Γ) : G ≃ₜ* G := D.extend (MulAut.conjNormal g)

theorem α_i (g : Γ) (n : N) : D.α g (D.i n) = D.i (MulAut.conjNormal g n) :=
  D.extends_on _ _

theorem α_mul (g h : Γ) (x : G) : D.α (g*h) x = D.α g (D.α h x) := by
  have he : D.α (g*h) = (D.α h).trans (D.α g) := by
    apply D.unique
    intro n
    change D.α (g*h) (D.i n) = D.α g (D.α h (D.i n))
    rw [D.α_i, D.α_i, D.α_i, map_mul]
    rfl
  rw [he]
  rfl

theorem α_one (x : G) : D.α 1 x = x :=
  (D.α 1).injective ((D.α_mul 1 1 x).symm.trans (by rw [one_mul]))

/-- An extension of lattice offsets to the discrete group. -/
def Offsets (a : Γ → G) : Prop :=
  ∀ (n : N) (g : Γ), a (n.val * g) = D.i n * a g

theorem cosets {g h : Γ} (he : QuotientGroup.mk' N g = QuotientGroup.mk' N h) :
    ∃ n : N, g = n.val*h := by
  have hn : g*h⁻¹ ∈ N := (QuotientGroup.eq_one_iff _).mp
    (show QuotientGroup.mk' N (g*h⁻¹) = 1 by rw [map_mul, map_inv, he, mul_inv_cancel])
  exact ⟨⟨g*h⁻¹,hn⟩,(inv_mul_cancel_right _ _).symm⟩

def rep (N : Subgroup Γ) [N.Normal] (q : Γ ⧸ N) : Γ := q.out

theorem rep_eq (q : Γ ⧸ N) : QuotientGroup.mk' N (rep N q) = q := Quotient.out_eq' q

theorem exists_offsets : ∃ a, D.Offsets a := by
  let s (g : Γ) := rep N (QuotientGroup.mk' N g)
  choose d hd using fun g : Γ => cosets
    (show QuotientGroup.mk' N g = QuotientGroup.mk' N (s g) from (rep_eq _).symm)
  refine ⟨fun g => D.i (d g), fun n g => ?_⟩
  have hs : s (n.val * g) = s g := by
    unfold s
    rw [map_mul, show QuotientGroup.mk' N n.val = 1 from (QuotientGroup.eq_one_iff _).mpr n.property,
      one_mul]
  rw [← map_mul]
  apply congrArg D.i
  apply Subtype.ext
  apply mul_right_cancel (b := s g)
  rw [← hs, ← hd, hs, Subgroup.coe_mul, mul_assoc, ← hd]

variable [IsTopologicalGroup G]

def inner (z : G) : G ≃ₜ* G where
  toMulEquiv := MulAut.conj z
  continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
  continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const

theorem α_sub (n : N) (x : G) : D.α n.val x = D.i n * x * (D.i n)⁻¹ := by
  have he : D.α n.val = inner (D.i n) := by
    apply D.unique
    intro m
    rw [D.α_i, MulAut.conjNormal_val]
    change D.i (n*m*n⁻¹) = D.i n * D.i m * (D.i n)⁻¹
    rw [map_mul, map_mul, map_inv]
  rw [he]
  rfl

def linear (a : Γ → G) (g : Γ) : G ≃ₜ* G := (D.α g).trans (inner (a g)⁻¹)

theorem linear_apply (a : Γ → G) (g : Γ) (x : G) :
    D.linear a g x = (a g)⁻¹ * D.α g x * a g := by
  change (a g)⁻¹ * D.α g x * ((a g)⁻¹)⁻¹ = _
  rw [inv_inv]

end MalcevLattice
end OneSided
