module

public import OneSided.TorusHolonomy
public import OneSided.LiftSpectrum
import Mathlib.Algebra.Module.ZLattice.Basic
import OneSided.SpectrumBridgeTorusGroup

/-!
# Removing a finite quotient by translations

Pull the fibre of zero back to the vector space. It is a full lattice
containing the original integer lattice. A change of basis presents the
same dynamical system on a standard torus, with no residual finite action.
-/

@[expose] public section
noncomputable section
open Function Topology Matrix
namespace OneSided

variable {n : ℕ} {M Δ : Type*} [TopologicalSpace M] [Group Δ] {r : ℝ}
    {f : M → M}

namespace TorusClassification

variable (C : TorusClassification f n Δ r)

def vectorProject : RealCoords n → M := C.project ∘ modOne

theorem vectorQuotient : IsQuotientMap C.vectorProject :=
  (C.isCovering.isLocalHomeomorph.isOpenMap.isQuotientMap
    C.isCovering.continuous C.surjective).comp modOne_quotient

variable (ht : ∀ g : Δ, ∃ v : RealCoords n, ∀ x : RealCoords n,
    C.action g (modOne x) = modOne (x + v))

include ht

private theorem translate_fibre (x y z : RealCoords n)
    (e : C.vectorProject x = C.vectorProject y) :
    C.vectorProject (x + z) = C.vectorProject (y + z) := by
  obtain ⟨g,hg⟩ := (C.fibres _ _).mp e
  obtain ⟨v,hv⟩ := ht g
  apply (C.fibres _ _).mpr
  refine ⟨g, ?_⟩
  rw [hv, add_right_comm, modOne_add, ← hv, hg, modOne_add]

private theorem translation_lattice :
    ∃ (Λ : Submodule ℤ (RealCoords n)) (_ : DiscreteTopology Λ), IsZLattice ℝ Λ ∧
      ∀ x y, C.vectorProject x = C.vectorProject y ↔ x - y ∈ Λ := by
  have h (x y : RealCoords n) :
      C.vectorProject x = C.vectorProject y ↔ C.vectorProject (x - y) = C.vectorProject 0 := by
    constructor
    · intro e
      simpa only [sub_eq_add_neg,add_neg_cancel] using C.translate_fibre ht x y (-y) e
    · intro e
      simpa only [sub_add_cancel,zero_add] using C.translate_fibre ht _ _ y e
  let L : AddSubgroup (RealCoords n) := {
    carrier := {x | C.vectorProject x = C.vectorProject 0}
    zero_mem' := rfl
    add_mem' := by
      intro x y hx hy
      exact (C.translate_fibre ht x 0 y hx).trans (by rw [zero_add]; exact hy)
    neg_mem' := by
      intro x hx
      change C.vectorProject (-x) = C.vectorProject 0
      simpa only [add_neg_cancel,zero_add] using (C.translate_fibre ht x 0 (-x) hx).symm }
  let Λ := L.toIntSubmodule
  have hd : DiscreteTopology Λ := by
    have hi : IsLocalHomeomorph C.vectorProject :=
      C.isCovering.isLocalHomeomorph.comp SpectrumBridge.modOne_local
    have hs : C.vectorProject '' (Λ : Set (RealCoords n)) ⊆ {C.vectorProject 0} := by
      rintro _ ⟨x,hx,rfl⟩
      exact hx
    exact (hi.isLocalHomeomorphOn.isDiscrete_of_image
      (Set.subsingleton_singleton.anti hs).isDiscrete).1
  refine ⟨Λ,hd,⟨?_⟩,h⟩
  apply top_unique
  rw [← (Pi.basisFun ℝ (Fin n)).span_eq]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  change C.project (modOne ((Pi.basisFun ℝ (Fin n)) i)) = C.project (modOne 0)
  apply congrArg C.project
  rw [modOne_eq, sub_zero, Pi.basisFun_apply]
  intro j
  exact ⟨if j = i then 1 else 0, by simp [Pi.single_apply]⟩

theorem translation_coordinates :
    ∃ (e : RealCoords n ≃L[ℝ] RealCoords n) (H : M ≃ₜ StandardTorus n),
      ∀ x, H (C.vectorProject x) = modOne (e x) := by
  obtain ⟨Λ,hd,hΛ,hp⟩ := C.translation_lattice ht
  let b := IsZLattice.basis Λ
  let B := b.ofZLatticeBasis ℝ
  let e := B.equivFunL
  have he (x : RealCoords n) : x ∈ Λ ↔ IntegerPoint (e x) := by
    exact (show x ∈ Λ ↔ x ∈ Submodule.span ℤ (Set.range B) by
      rw [show Submodule.span ℤ (Set.range B) = Λ from b.ofZLatticeBasis_span ℝ]).trans
        (B.mem_span_iff_repr_mem ℤ x)
  refine ⟨e, matching_quotients C.vectorQuotient
    (modOne_quotient.comp e.toHomeomorph.isQuotientMap) (fun x y ↦ ?_)⟩
  change _ ↔ modOne (e x) = modOne (e y)
  rw [hp, he, map_sub, modOne_eq]

omit ht in
private theorem transport_eigen (e D : RealCoords n ≃L[ℝ] RealCoords n)
    (h : ∀ t, C.lift (e.symm t) = e.symm (D t))
    {z : ℂ} (hz : RealEigenvalue D.toLinearEquiv.toLinearMap z) :
    RealEigenvalue C.lift.toLinearEquiv.toLinearMap z := by
  obtain ⟨x,y,hne,hx,hy⟩ := hz
  change D x = _ at hx
  change D y = _ at hy
  refine ⟨e.symm x,e.symm y, ?_, ?_, ?_⟩
  · exact hne.imp (fun h ↦ (map_ne_zero_iff e.symm e.symm.injective).mpr h)
      (fun h ↦ (map_ne_zero_iff e.symm e.symm.injective).mpr h)
  · change C.lift _ = _
    rw [h,hx,map_sub,map_smul,map_smul]
  · change C.lift _ = _
    rw [h,hy,map_add,map_smul,map_smul]

/-- The standard torus and the same modulus, with no finite action left. -/
theorem of_translations :
    ∃ (H : M ≃ₜ StandardTorus n) (T : StandardTorus n ≃ₜ StandardTorus n)
      (B : (Matrix (Fin n) (Fin n) ℤ)ˣ),
      (∀ x, H (f x) = T (H x)) ∧
      (∀ x, T (modOne x) = modOne (B.val.map (Int.castRingHom ℝ) *ᵥ x)) ∧
      (∀ z : ℂ, (B.val.charpoly.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ = r ∨ 1 < ‖z‖) := by
  obtain ⟨e,H,hH⟩ := C.translation_coordinates ht
  let T := H.symm.trans (C.conj.trans (C.model.trans (C.conj.symm.trans H)))
  have hT (x : M) : H (f x) = T (H x) := by
    change H (f x) = H (C.conj.symm (C.model (C.conj (H.symm (H x)))))
    rw [H.symm_apply_apply, ← C.conjugacy, C.conj.symm_apply_apply]
  let D := e.symm.trans (C.lift.trans e)
  have hD (x : RealCoords n) : T (modOne x) = modOne (D x) := by
    have hf : f (C.vectorProject (e.symm x)) = C.vectorProject (C.lift (e.symm x)) := by
      change f (C.project (modOne (e.symm x))) = C.project (modOne (C.lift (e.symm x)))
      rw [← C.intertwines, C.linear_lift]
    change T (modOne x) = modOne (e (C.lift (e.symm x)))
    rw [← hH, ← hf, hT, hH, e.apply_symm_apply]
  have hi (x : RealCoords n) : IntegerPoint (D x) ↔ IntegerPoint x := by
    have he := T.injective.eq_iff (a := modOne x) (b := modOne 0)
    rw [hD,hD,modOne_eq,modOne_eq,map_zero D,sub_zero,sub_zero] at he
    exact he
  obtain ⟨B,hB,-⟩ := integral_lift_matrix D hi
  refine ⟨H,T,B,hT,fun x ↦ ?_,fun z hz ↦ ?_⟩
  · rw [hD,hB,LinearMap.toMatrix'_mulVec]
    rfl
  · have he := C.transport_eigen e D (by
      intro t
      exact (e.symm_apply_apply _).symm) ((isRoot_integer_iff _ _ hB z).mp hz)
    exact (lt_or_gt_of_ne (C.hyperbolic z he)).imp (C.stable z he) id

end TorusClassification
end OneSided
