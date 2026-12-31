module

public import OneSided.VectorModelDeck

/-!
# Normalizing affine transformations of the actual orbit quotient

A normalizing affine transformation induces a homeomorphism of the
quotient. Given a conjugacy with this homeomorphism, the required affine
lift and its covering projection are obtained directly.
-/

@[expose] public section
noncomputable section
namespace OneSided.AffineDeck
open Function Topology

variable {G Γ : Type*} [Group G] [TopologicalSpace G] [Group Γ] (D : AffineDeck G Γ)

def relation : Setoid G :=
  letI := D.action
  MulAction.orbitRel Γ G

/-- Orbit space for a torsion-free discrete affine group. -/
abbrev Space := Quotient D.relation

def proj : G → D.Space := Quotient.mk D.relation

theorem proj_eq (x y : G) : D.proj x = D.proj y ↔ ∃ g : Γ, D.act g y = x :=
  Quotient.eq''

theorem quotient : IsQuotientMap D.proj := isQuotientMap_quotient_mk'

theorem covering [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] :
    IsCoveringMap D.proj := by
  let _ := D.action
  have : ContinuousConstSMul Γ G := D.continuous
  have : ProperlyDiscontinuousSMul Γ G := D.proper
  have : IsCancelSMul Γ G := D.free
  exact (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
    (G := Γ) (E := G)).isCoveringMap

theorem effective [IsTopologicalGroup G] (g : Γ) (he : ∀ x, D.act g x = x) : g = 1 := by
  let _ := D.action
  exact isCancelSMul_iff_eq_one_of_smul_eq.mp D.free _ 1 (he _)

/-- A normalizing element of the affine group, with the induced
automorphism on the discrete subgroup. -/
structure Normalizing where
  offset : G
  L : G ≃ₜ* G
  φ : Γ ≃* Γ
  normalizes : ∀ g x, offset * L (D.act g x) = D.act (φ g) (offset * L x)

namespace Normalizing
variable {D} [IsTopologicalGroup G] (A : D.Normalizing)

def lift : G ≃ₜ G := A.L.toHomeomorph.trans (Homeomorph.mulLeft A.offset)

theorem lift_apply (x : G) : A.lift x = A.offset * A.L x := rfl

theorem equivariant (g : Γ) (x : G) : A.lift (D.act g x) = D.act (A.φ g) (A.lift x) :=
  A.normalizes g x

theorem equivariant_inv (g : Γ) (x : G) :
    A.lift.symm (D.act g x) = D.act (A.φ.symm g) (A.lift.symm x) := by
  apply A.lift.injective
  rw [Homeomorph.apply_symm_apply, A.equivariant, A.φ.apply_symm_apply,
    Homeomorph.apply_symm_apply]

/-- The induced automorphism of the orbit quotient. -/
def induced : D.Space ≃ₜ D.Space where
  toFun := Quotient.lift (D.proj ∘ A.lift) (by
    rintro _ y ⟨g,rfl⟩
    exact (D.proj_eq _ _).mpr ⟨A.φ g,(A.equivariant g y).symm⟩)
  invFun := Quotient.lift (D.proj ∘ A.lift.symm) (by
    rintro _ y ⟨g,rfl⟩
    exact (D.proj_eq _ _).mpr ⟨A.φ.symm g,(A.equivariant_inv g y).symm⟩)
  left_inv := by
    intro z
    obtain ⟨x,rfl⟩ := D.quotient.surjective z
    exact congrArg D.proj (A.lift.symm_apply_apply x)
  right_inv := by
    intro z
    obtain ⟨x,rfl⟩ := D.quotient.surjective z
    exact congrArg D.proj (A.lift.apply_symm_apply x)
  continuous_toFun := D.quotient.continuous_iff.mpr (D.quotient.continuous.comp A.lift.continuous)
  continuous_invFun := D.quotient.continuous_iff.mpr (D.quotient.continuous.comp A.lift.symm.continuous)

theorem induced_proj (x : G) : A.induced (D.proj x) = D.proj (A.offset * A.L x) := rfl

variable {X : Type*} [TopologicalSpace X] {f : X ≃ₜ X}

/-- A conjugacy on the quotient gives the entire covering presentation.
There is no choice of a lift of the conjugacy. -/
def presentation [LocallyCompactSpace G] [T2Space G] (H : X ≃ₜ D.Space)
    (h : Semiconj H f A.induced) : AffineLift f G Γ where
  p := H.symm ∘ D.proj
  covering := D.covering.homeomorph_comp H.symm
  onto := H.symm.surjective.comp D.quotient.surjective
  a := D.a
  B := D.B
  mul := D.mul
  effective := D.effective
  fibres x y := H.symm.injective.eq_iff.trans (D.proj_eq x y)
  finite := D.finite
  offset := A.offset
  L := A.L
  intertwine := by
    intro x
    apply H.injective
    rw [h, comp_apply, comp_apply, H.apply_symm_apply, H.apply_symm_apply, A.induced_proj]

end Normalizing
end OneSided.AffineDeck
