module

public import OneSided.MalcevRepRank
public import OneSided.MalcevRepCube

/-!
# Polynomial extensions in integral Malcev coordinates

A homomorphism of groups given by triangular polynomial coordinates
extends uniquely to a polynomial map on all real points. In exponential
coordinates this map is real linear. An isomorphism has a polynomial
inverse even when the chosen systems of integral coordinates differ.
-/

@[expose] public section
noncomputable section
namespace OneSided.MalcevRep.Coordinates
open Set Function

variable {Γ Δ Λ : Type*} [Group Γ] [Group Δ] [Group Λ]
    (C : Coordinates (⊤ : Subgroup Γ)) (D : Coordinates (⊤ : Subgroup Δ))
    (E : Coordinates (⊤ : Subgroup Λ))

/-- Use the actual polynomial group as the completion. -/
def completion : RealCompletion Γ where
  G := Point C.realLaw
  d := C.d
  chart := C.realLaw.chart
  i := C.embed
  finite := by
    rw [(MonoidHom.ker_eq_bot_iff C.embed).mpr C.embed_injective]
    infer_instance
  discrete := C.embed_discrete
  cover := C.embed_cocompact

theorem dim_eq (e : Γ ≃* Δ) : C.d = D.d := C.completion.dim_eq D.completion e

variable (f : Γ →* Δ)

/-- Extend a discrete homomorphism in the chosen coordinates. -/
def prolong (x : Vec C.d) : Vec D.d :=
  (C.completion.map D.completion f (⟨x⟩ : Point C.realLaw) : Point D.realLaw).val

theorem prolong_linear (x : Vec C.d) :
    C.prolong D f x = D.realLaw.exp
      (C.completion.linear D.completion f (C.realLaw.log x)) := by
  have h := C.completion.linear_log D.completion f (⟨x⟩ : Point C.realLaw)
  have he := congrArg D.completion.chart.Exp h
  rw [Homeomorph.apply_symm_apply] at he
  exact congrArg Point.val he.symm

theorem prolong_poly : PMap (C.prolong D f) := by
  rw [show C.prolong D f = _ from funext (C.prolong_linear D f)]
  exact D.realLaw.exp_poly.comp ((PMap.lin
    (C.completion.linear D.completion f).toContinuousLinearMap).comp C.realLaw.log_poly)

@[simp] theorem prolong_grid (a : Γ) :
    C.prolong D f (C.c a) = D.c (f a) :=
  congrArg Point.val (C.completion.map_apply D.completion f a)

theorem prolong_unique : ∃! F : Vec C.d → Vec D.d,
    PMap F ∧ ∀ a : Γ, F (C.c a) = D.c (f a) :=
  ⟨C.prolong D f,⟨C.prolong_poly D f,C.prolong_grid D f⟩,fun _ h =>
    funext (C.ext_grid h.1 (C.prolong_poly D f) (fun a =>
      (h.2 a).trans (C.prolong_grid D f a).symm))⟩

theorem prolong_mul (x y : Vec C.d) :
    C.prolong D f (C.law.op (x,y)) =
      D.law.op (C.prolong D f x,C.prolong D f y) :=
  congrArg Point.val (map_mul (C.completion.map D.completion f)
    (⟨x⟩ : Point C.realLaw) (⟨y⟩ : Point C.realLaw))

theorem prolong_id (x : Vec C.d) :
    C.prolong C (MonoidHom.id Γ) x = x :=
  C.ext_grid (C.prolong_poly C _) PMap.id (fun a => C.prolong_grid C _ a) x

theorem prolong_comp (g : Δ →* Λ) (x : Vec C.d) :
    C.prolong E (g.comp f) x = D.prolong E g (C.prolong D f x) :=
  C.ext_grid (C.prolong_poly E _) ((D.prolong_poly E g).comp (C.prolong_poly D f))
    (fun a => by simp) x

theorem prolong_inverse (e : Γ ≃* Δ) (x : Vec C.d) :
    D.prolong C e.symm.toMonoidHom (C.prolong D e.toMonoidHom x) = x :=
  C.ext_grid ((D.prolong_poly C _).comp (C.prolong_poly D _))
    PMap.id (fun a => by simp) x

end OneSided.MalcevRep.Coordinates
