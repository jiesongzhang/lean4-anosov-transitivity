module

public import OneSided.CoverUniform
public import Mathlib.Tactic.Group

/-!
# An arbitrary affine lift and its recentering

The lift may have a nonzero translation part. Once a fixed point of
the lift has been found, moving the origin there does not change the
linear deck representation or its kernel.
-/

@[expose] public section
noncomputable section

open Function Set
namespace OneSided

variable {G X Γ : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [Group Γ]

/-- An affine presentation without a specified origin fixed by the
dynamics and without an assumed hyperbolic linear part. -/
structure AffineLift (f : X ≃ₜ X) (G Γ : Type*) [Group G] [TopologicalSpace G] [Group Γ] where
  p : G → X
  covering : IsCoveringMap p
  onto : Surjective p
  a : Γ → G
  B : Γ → G ≃ₜ* G
  mul : ∀ g h x, a (g * h) * B (g * h) x = a g * B g (a h * B h x)
  effective : ∀ g, (∀ x, a g * B g x = x) → g = 1
  fibres : ∀ x y, p x = p y ↔ ∃ g, a g * B g y = x
  finite : (range (fun g => (B g).toHomeomorph)).Finite
  offset : G
  L : G ≃ₜ* G
  intertwine : ∀ x, p (offset * L x) = f (p x)

namespace AffineLift

variable {f : X ≃ₜ X} (D : AffineLift f G Γ)

/-- The affine presentation of the underlying space. -/
def space : AffineCover (Homeomorph.refl X) G Γ where
  p := D.p
  covering := D.covering
  onto := D.onto
  a := D.a
  B := D.B
  mul := D.mul
  effective := D.effective
  fibres := D.fibres
  finite := D.finite
  L := ContinuousMulEquiv.refl G
  intertwine _ := rfl

/-- The translation subgroup of the original deck action. -/
abbrev N := D.space.N

/-- Conjugate the deck action and projection by left translation to
an arbitrary fixed point of the affine lift. -/
def recenter [IsTopologicalGroup G] {u : G} (hu : D.offset * D.L u = u) :
    AffineCover f G Γ where
  p := fun x => D.p (u*x)
  covering := D.covering.comp_homeomorph (Homeomorph.mulLeft u)
  onto := D.onto.comp (Homeomorph.mulLeft u).surjective
  a := fun g => u⁻¹ * D.a g * D.B g u
  B := D.B
  mul := by
    intro g h x
    calc
      _ = u⁻¹ * (D.a (g*h) * D.B (g*h) (u*x)) := by rw [map_mul]; group
      _ = u⁻¹ * (D.a g * D.B g (D.a h * D.B h (u*x))) := by rw [D.mul]
      _ = _ := by simp only [map_mul,map_inv]; group
  effective := by
    intro g hg
    apply D.effective g
    intro x
    have h := hg (u⁻¹*x)
    rw [map_mul,map_inv] at h
    calc
      _ = u * (u⁻¹ * D.a g * D.B g u * ((D.B g u)⁻¹ * D.B g x)) := by group
      _ = x := by rw [h]; group
  fibres := by
    intro x y
    rw [D.fibres]
    apply exists_congr
    intro g
    rw [map_mul,← inv_mul_eq_iff_eq_mul]
    group
  finite := D.finite
  L := D.L
  intertwine := by
    intro x
    rw [← D.intertwine,map_mul,← mul_assoc,hu]

end AffineLift
end OneSided
