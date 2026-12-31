module

public import OneSided.IntegralLift
import Mathlib.GroupTheory.OrderOfElement

/-!
# Normalization of the full finite deck action

The lift of the time-one dynamics conjugates each deck transformation to
another one. A single positive power commutes with the entire finite action.
-/

@[expose] public section
open Function
namespace OneSided.TorusClassification

variable {n : ℕ} {M Δ : Type*} [TopologicalSpace M] [Group Δ] {r : ℝ}
    {f : M → M} (C : TorusClassification f n Δ r)

theorem action_cancel {g h : Δ} (t : StandardTorus n)
    (e : C.action g t = C.action h t) : g = h := by
  apply inv_mul_eq_one.mp
  apply C.free _ t
  rw [map_mul]
  change C.action g⁻¹ (C.action h t) = t
  rw [← e]
  change (C.action g⁻¹ * C.action g) t = t
  rw [← map_mul, inv_mul_cancel, map_one]
  rfl

theorem project_action (g : Δ) (t : StandardTorus n) :
    C.project (C.action g t) = C.project t :=
  (C.fibres _ _).mpr ⟨g,rfl⟩

theorem normalizes : ∃ σ : Δ ≃* Δ, ∀ (g : Δ) (t : StandardTorus n),
    C.toral (C.action g t) = C.action (σ g) (C.toral t) := by
  have h (g : Δ) : ∃ h : Δ, ∀ t, C.toral (C.action g t) = C.action h (C.toral t) := by
    obtain ⟨h, he⟩ := (C.fibres (C.toral (C.action g 0)) (C.toral 0)).mp (by
      rw [C.intertwines, C.intertwines, C.project_action])
    refine ⟨h, congrFun (C.isCovering.eq_of_comp_eq
      (C.toral.continuous.comp (C.action g).continuous)
      ((C.action h).continuous.comp C.toral.continuous) ?_ 0 he.symm)⟩
    ext t
    simp only [comp_apply, C.project_action]
    rw [C.intertwines,C.intertwines,C.project_action]
  choose σ hσ using h
  have hi : Injective σ := by
    intro a b e
    apply C.action_cancel 0
    apply C.toral.injective
    rw [hσ, hσ, e]
  have := C.finite
  refine ⟨{ Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hi) with map_mul' := ?_ }, hσ⟩
  intro a b
  apply C.action_cancel (C.toral 0)
  change C.action (σ (a * b)) (C.toral 0) = C.action (σ a * σ b) (C.toral 0)
  rw [← hσ, map_mul, map_mul]
  change C.toral (C.action a (C.action b 0)) = C.action (σ a) (C.action (σ b) (C.toral 0))
  rw [hσ, hσ]

theorem commutes_power : ∃ m : ℕ, 0 < m ∧ ∀ (g : Δ) (t : StandardTorus n),
    C.toral^[m] (C.action g t) = C.action g (C.toral^[m] t) := by
  have := C.finite
  obtain ⟨σ,hσ⟩ := C.normalizes
  let s : Equiv.Perm Δ := σ.toEquiv
  have h (m : ℕ) (g : Δ) (t : StandardTorus n) :
      C.toral^[m] (C.action g t) = C.action ((s ^ m) g) (C.toral^[m] t) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [iterate_succ_apply', ih, hσ, pow_succ', iterate_succ_apply']
      rfl
  obtain ⟨m,hm,e⟩ := (isOfFinOrder_of_finite s).exists_pow_eq_one
  exact ⟨m,hm,fun g t ↦ by rw [h m g t,e]; rfl⟩

end OneSided.TorusClassification
