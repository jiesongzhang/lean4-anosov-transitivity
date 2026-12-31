module

public import OneSided.TorusDescent

/-!
# Orbit spaces and the dynamical diagram for a finite affine quotient

For a group homomorphism into the homeomorphism group we use the actual
orbit quotient with its quotient topology. No choice of an action instance
is required at the call site. Both quotient projections are covering maps.
-/

@[expose] public section
noncomputable section
open Function Topology
namespace OneSided

namespace Orbit
variable {H Y : Type*} [Group H] [TopologicalSpace Y] (ρ : H →* (Y ≃ₜ Y))

/-- Evaluation action of the given representation. -/
@[instance_reducible] def action : MulAction H Y where
  smul g y := ρ g y
  one_smul y := by change ρ 1 y = y; rw [map_one]; rfl
  mul_smul g h y := by change ρ (g * h) y = ρ g (ρ h y); rw [map_mul]; rfl

abbrev Space := letI := action ρ; Quotient (MulAction.orbitRel H Y)

def mk : Y → Space ρ :=
  letI := action ρ
  Quotient.mk (MulAction.orbitRel H Y)

theorem eq (x y : Y) : mk ρ x = mk ρ y ↔ ∃ g, ρ g y = x := by
  let := action ρ
  exact Quotient.eq.trans MulAction.mem_orbit_iff

theorem quotient : IsQuotientMap (mk ρ) := by
  let := action ρ
  exact isQuotientMap_quotient_mk'

theorem covering [Finite H] [LocallyCompactSpace Y] [T2Space Y]
    (hf : ∀ g y, ρ g y = y → g = 1) : IsCoveringMap (mk ρ) := by
  let := action ρ
  have : ContinuousConstSMul H Y := ⟨fun g => (ρ g).continuous⟩
  have : ProperlyDiscontinuousSMul H Y := ⟨fun _ _ => Set.toFinite _⟩
  have : IsCancelSMul H Y := isCancelSMul_iff_eq_one_of_smul_eq.mpr hf
  exact isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul.isCoveringMap

end Orbit

variable {V Γ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Group Γ]

omit [NormedSpace ℝ V] in
theorem torusMk_covering (Λ : Submodule ℤ V) [DiscreteTopology Λ] :
    IsCoveringMap (torusMk Λ) :=
  (Λ.toAddSubgroup.isAddQuotientCoveringMap_of_comm (isDiscrete_iff_discreteTopology.mpr (show DiscreteTopology Λ from inferInstance))).isCoveringMap

namespace VectorDeck

variable [FiniteDimensional ℝ V] {N : Subgroup Γ} [N.Normal] {Λ : Submodule ℤ V}
  (D : VectorDeck N Λ)

/-- The composite projection onto the residual orbit space. -/
def project : V → Orbit.Space D.residual := Orbit.mk D.residual ∘ torusMk Λ

theorem quotient : IsQuotientMap D.project :=
  (Orbit.quotient D.residual).comp (torusMk_quotient Λ)

theorem fibres (x y : V) :
    D.project x = D.project y ↔ ∃ g, D.act g y = x := by
  rw [project,comp_apply,comp_apply,Orbit.eq]
  constructor
  · rintro ⟨c,h⟩
    obtain ⟨g,rfl⟩ := (QuotientGroup.mk'_surjective N) c
    change D.residual (QuotientGroup.mk g) _ = _ at h
    rw [D.residual_mk] at h
    obtain ⟨n,_,hn⟩ := (D.same_fibre _ _).mp h.symm
    exact ⟨n * g,by rw [D.mul,hn]⟩
  · rintro ⟨g,rfl⟩
    exact ⟨QuotientGroup.mk g, D.residual_mk g y⟩

/-- A model projection with exactly the deck orbits as fibres exhibits its
target as the orbit space of the residual group on the torus. -/
theorem orbit_homeomorph {X : Type*} [TopologicalSpace X] {p : V → X}
    (hp : IsQuotientMap p) (ho : ∀ x y, p x = p y ↔ ∃ g, D.act g y = x) :
    ∃ e : X ≃ₜ Orbit.Space D.residual, ∀ x, e (p x) = D.project x :=
  matching_quotients hp D.quotient fun x y => (ho x y).trans (D.fibres x y).symm

omit [N.Normal] [FiniteDimensional ℝ V]

/-- If L conjugates deck transformations and preserves the translation
subgroup, it induces a toral automorphism. -/
theorem lift_torus (L : V ≃L[ℝ] V) (θ : Γ ≃* Γ)
    (ht : ∀ g, θ g ∈ N ↔ g ∈ N)
    (hL : ∀ g x, L (D.act g x) = D.act (θ g) (L x)) :
    ∃ A : RealTorus Λ ≃ₜ RealTorus Λ, ∀ x, A (torusMk Λ x) = torusMk Λ (L x) := by
  apply descend_through_quotient (torusMk_quotient Λ) L.toHomeomorph
  intro x y
  change _ ↔ torusMk Λ (L x) = torusMk Λ (L y)
  rw [D.same_fibre,D.same_fibre]
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact ⟨θ g,(ht g).mpr hg,(hL g y).symm⟩
  · rintro ⟨k,hk,he⟩
    obtain ⟨g,rfl⟩ := θ.surjective k
    exact ⟨g,(ht g).mp hk, L.injective ((hL g y).trans he)⟩

theorem map_lattice_iff (L : V ≃L[ℝ] V) (θ : Γ ≃* Γ)
    (ht : ∀ g, θ g ∈ N ↔ g ∈ N)
    (hL : ∀ g x, L (D.act g x) = D.act (θ g) (L x)) (x : V) :
    L x ∈ Λ ↔ x ∈ Λ := by
  obtain ⟨A,ha⟩ := D.lift_torus L θ ht hL
  have hh := A.injective.eq_iff (a := torusMk Λ x) (b := torusMk Λ 0)
  rwa [ha,ha,map_zero,torusMk_eq,torusMk_eq,sub_zero,sub_zero] at hh

end VectorDeck
end OneSided
