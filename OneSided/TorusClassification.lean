module

public import OneSided.TorusOrbits
public import OneSided.RealHyperbolic
public import Mathlib.Topology.Instances.AddCircle.Real

/-!
# The classification conclusion on (ℝ/ℤ)ⁿ

The finite group acts freely by affine maps. The linear lift preserves the
integer lattice in both directions, and its complex eigenvalue equation is
written in terms of real and imaginary parts of the putative eigenvector.
The dynamics, including the conjugacy, are for the original time-one map.
-/

@[expose] public section
noncomputable section
open Function Topology
namespace OneSided

abbrev RealCoords (n : ℕ) := Fin n → ℝ
abbrev StandardTorus (n : ℕ) := UnitAddTorus (Fin n)

variable {n : ℕ} {X H : Type*} [TopologicalSpace X] [Group H]

def modOne (x : RealCoords n) : StandardTorus n := fun i => (x i : UnitAddCircle)
def IntegerPoint (x : RealCoords n) : Prop := ∀ i, ∃ z : ℤ, (z : ℝ) = x i

theorem modOne_quotient : IsQuotientMap (@modOne n) := by
  have h : IsOpenQuotientMap (fun x : ℝ => (x : UnitAddCircle)) :=
    QuotientAddGroup.isOpenQuotientMap_mk
  exact (IsOpenQuotientMap.piMap (A := fun _ : Fin n => ℝ)
    (B := fun _ : Fin n => UnitAddCircle) (fun _ => h)).isQuotientMap

theorem modOne_eq (x y : RealCoords n) : modOne x = modOne y ↔ IntegerPoint (x - y) := by
  rw [funext_iff]
  apply forall_congr'
  intro i
  change (x i : UnitAddCircle) = (y i : UnitAddCircle) ↔ ∃ z : ℤ, (z : ℝ) = x i - y i
  rw [← sub_eq_zero,← AddCircle.coe_sub,AddCircle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul,mul_one]

/-- Conjugate a representation by a fixed change of coordinates. -/
def transportAction {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (ρ : H →* (Y ≃ₜ Y)) (e : Y ≃ₜ Z) : H →* (Z ≃ₜ Z) where
  toFun g := (e.symm.trans (ρ g)).trans e
  map_one' := by
    apply Homeomorph.ext
    intro z
    change e (ρ 1 (e.symm z)) = z
    rw [map_one]
    exact e.apply_symm_apply z
  map_mul' g h := by
    apply Homeomorph.ext
    intro z
    change e (ρ (g * h) (e.symm z)) = e (ρ g (e.symm (e (ρ h (e.symm z)))))
    rw [map_mul,Homeomorph.symm_apply_apply]
    rfl

theorem transportAction_apply {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (ρ : H →* (Y ≃ₜ Y)) (e : Y ≃ₜ Z) (g : H) (y : Y) :
    transportAction ρ e g (e y) = e (ρ g y) := by
  change e (ρ g (e.symm (e y))) = _
  rw [Homeomorph.symm_apply_apply]

/-- A witness for the finite affine quotient conclusion, with all spaces,
maps, covering properties and conjugacy equations specified. -/
structure TorusClassification (f : X → X) (n : ℕ) (H : Type*) [Group H] (r : ℝ) where
  finite : Finite H
  action : H →* (StandardTorus n ≃ₜ StandardTorus n)
  free : ∀ g t, action g t = t → g = 1
  affine : ∀ g, ∃ a : RealCoords n ≃ᵃ[ℝ] RealCoords n, ∀ x,
    action g (modOne x) = modOne (a x)
  covering : IsCoveringMap (Orbit.mk action)
  lift : RealCoords n ≃L[ℝ] RealCoords n
  integral : ∀ x, IntegerPoint (lift x) ↔ IntegerPoint x
  hyperbolic : LiftHyperbolic lift.toLinearEquiv.toLinearMap
  stable : ∀ z, RealEigenvalue lift.toLinearEquiv.toLinearMap z → ‖z‖ < 1 → ‖z‖ = r
  toral : StandardTorus n ≃ₜ StandardTorus n
  linear_lift : ∀ x, toral (modOne x) = modOne (lift x)
  model : Orbit.Space action ≃ₜ Orbit.Space action
  descends : ∀ t, model (Orbit.mk action t) = Orbit.mk action (toral t)
  conj : X ≃ₜ Orbit.Space action
  conjugacy : ∀ x, conj (f x) = model (conj x)

namespace VectorDeck
variable {Γ : Type*} [Group Γ] {N : Subgroup Γ} [N.Normal]
  {Λ : Submodule ℤ (RealCoords n)} (D : VectorDeck N Λ)

/-- Change from the translation quotient to the usual coordinates on a torus. -/
theorem standard (hΛ : ∀ x, x ∈ Λ ↔ IntegerPoint x) :
    ∃ e : RealTorus Λ ≃ₜ StandardTorus n, ∀ x, e (torusMk Λ x) = modOne x := by
  apply matching_quotients (torusMk_quotient Λ) modOne_quotient
  intro x y
  rw [torusMk_eq,hΛ,modOne_eq]

/-- The complete finite quotient construction in integral coordinates. -/
theorem classification [N.FiniteIndex] {f : X ≃ₜ X} {p : RealCoords n → X}
    (hp : IsQuotientMap p) (ho : ∀ x y, p x = p y ↔ ∃ g, D.act g y = x)
    (hΛ : ∀ x, x ∈ Λ ↔ IntegerPoint x)
    (L : RealCoords n ≃L[ℝ] RealCoords n) (θ : Γ ≃* Γ) (ht : ∀ g, θ g ∈ N ↔ g ∈ N)
    (hL : ∀ g x, L (D.act g x) = D.act (θ g) (L x))
    (hsemi : ∀ x, p (L x) = f (p x))
    {r : ℝ} (hh : LiftHyperbolic L.toLinearEquiv.toLinearMap)
    (hs : ∀ z, RealEigenvalue L.toLinearEquiv.toLinearMap z → ‖z‖ < 1 → ‖z‖ = r) :
    Nonempty (TorusClassification f n (Γ ⧸ N) r) := by
  obtain ⟨e,he⟩ := standard hΛ
  let ρ := transportAction D.residual e
  have act (g : Γ) (x : RealCoords n) :
      ρ (QuotientGroup.mk g) (modOne x) = modOne (D.act g x) := by
    rw [← he,← he,transportAction_apply,D.residual_mk]
  have free (c : Γ ⧸ N) (t : StandardTorus n) (h : ρ c t = t) : c = 1 := by
    obtain ⟨u,rfl⟩ := e.surjective t
    rw [transportAction_apply] at h
    exact D.residual_free _ _ (e.injective h)
  have affine (c : Γ ⧸ N) : ∃ a : RealCoords n ≃ᵃ[ℝ] RealCoords n,
      ∀ x, ρ c (modOne x) = modOne (a x) := by
    obtain ⟨g,rfl⟩ := (QuotientGroup.mk'_surjective N) c
    exact ⟨_,act g⟩
  let π := Orbit.mk ρ ∘ modOne
  have hπ : IsQuotientMap π := (Orbit.quotient ρ).comp modOne_quotient
  have fibres' (x y : RealCoords n) : p x = p y ↔ π x = π y := by
    rw [ho,← D.fibres, project,comp_apply,comp_apply,Orbit.eq]
    change _ ↔ Orbit.mk ρ (modOne x) = Orbit.mk ρ (modOne y)
    rw [Orbit.eq,← he,← he]
    apply exists_congr
    intro c
    rw [transportAction_apply,e.injective.eq_iff]
  obtain ⟨q,hq⟩ := matching_quotients hp hπ fibres'
  obtain ⟨a,ha⟩ := D.lift_torus L θ ht hL
  let A := (e.symm.trans a).trans e
  have hA (x : RealCoords n) : A (modOne x) = modOne (L x) := by
    change e (a (e.symm (modOne x))) = _
    rw [← he, Homeomorph.symm_apply_apply,ha,he]
  let F := (q.symm.trans f).trans q
  have hf (x : X) : q (f x) = F (q x) := by
    change _ = q (f (q.symm (q x)))
    rw [Homeomorph.symm_apply_apply]
  refine ⟨⟨inferInstance,ρ,free,affine,Orbit.covering ρ free,L,?_,hh,hs,A,hA,F,?_,q,hf⟩⟩
  · intro x
    rw [← hΛ,← hΛ,D.map_lattice_iff L θ ht hL]
  · intro t
    obtain ⟨x,rfl⟩ := modOne_quotient.surjective t
    rw [hA]
    change F (π x) = π (L x)
    rw [← hq,← hf,← hsemi,hq]

end VectorDeck
end OneSided
