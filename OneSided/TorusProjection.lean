module

public import OneSided.TorusClassification
public import OneSided.SpectrumBridgeTorusDimension

/-!
# The finite torus covering of the original manifold

The fibers of the projection have exactly the order of the finite group.
The lift of the original time-one map is an additive homeomorphism.
-/

@[expose] public section
noncomputable section
open Function
namespace OneSided

variable {n : ℕ}
theorem modOne_add (x y : RealCoords n) : modOne (x + y) = modOne x + modOne y := by
  funext i
  exact AddCircle.coe_add (p := (1 : ℝ)) (x i) (y i)

namespace TorusClassification

variable {M Δ : Type*} [TopologicalSpace M] [Group Δ] {r : ℝ}
    {f : M → M} (C : TorusClassification f n Δ r)

def project : StandardTorus n → M := C.conj.symm ∘ Orbit.mk C.action

theorem isCovering : IsCoveringMap C.project := C.covering.homeomorph_comp C.conj.symm

theorem surjective : Surjective C.project :=
  C.conj.symm.surjective.comp (Orbit.quotient C.action).surjective

theorem fibres (x y : StandardTorus n) : C.project x = C.project y ↔ ∃ g, C.action g y = x :=
  C.conj.symm.injective.eq_iff.trans (Orbit.eq _ _ _)

theorem intertwines : Semiconj C.project C.toral f := by
  intro t
  apply C.conj.injective
  rw [C.conjugacy,project,comp_apply,comp_apply,C.conj.apply_symm_apply,
    C.conj.apply_symm_apply,C.descends]

theorem toral_add (s t : StandardTorus n) : C.toral (s + t) = C.toral s + C.toral t := by
  obtain ⟨x,rfl⟩ := modOne_quotient.surjective s
  obtain ⟨y,rfl⟩ := modOne_quotient.surjective t
  rw [← modOne_add,C.linear_lift,map_add,modOne_add,C.linear_lift,C.linear_lift]

def automorphism : StandardTorus n ≃ₜ+ StandardTorus n where
  toFun := C.toral
  invFun := C.toral.symm
  left_inv := C.toral.symm_apply_apply
  right_inv := C.toral.apply_symm_apply
  map_add' := C.toral_add
  continuous_toFun := C.toral.continuous
  continuous_invFun := C.toral.symm.continuous

theorem fibre_equiv (x : M) : Nonempty (Δ ≃ {t // C.project t = x}) := by
  obtain ⟨y,rfl⟩ := C.surjective x
  let u : Δ → {t // C.project t = C.project y} :=
    fun g => ⟨C.action g y, (C.fibres _ _).mpr ⟨g,rfl⟩⟩
  refine ⟨Equiv.ofBijective u ⟨?_,?_⟩⟩
  · intro g h e
    have hh : C.action g y = C.action h y := congrArg Subtype.val e
    apply inv_mul_eq_one.mp
    apply C.free _ y
    rw [map_mul]
    change C.action g⁻¹ (C.action h y) = y
    rw [← hh]
    change (C.action g⁻¹ * C.action g) y = y
    rw [← map_mul,inv_mul_cancel,map_one]
    rfl
  · intro t
    obtain ⟨g,hg⟩ := (C.fibres _ _).mp t.property
    exact ⟨g,Subtype.ext hg⟩

theorem finite_fibre (x : M) : Finite {t // C.project t = x} := by
  have : Finite Δ := C.finite
  exact Finite.of_equiv _ (C.fibre_equiv x).some

theorem degree (x : M) : Nat.card {t // C.project t = x} = Nat.card Δ :=
  Nat.card_congr (C.fibre_equiv x).some.symm

end TorusClassification
end OneSided
