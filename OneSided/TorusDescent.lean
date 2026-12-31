module

public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.Covering.Quotient

/-!
# From an affine action on the vector cover to a free action on the torus

The translation subgroup acts on vectors, and the quotient group acts on the
translation quotient. Freeness on the latter requires lifting a fixed point
and cancelling a translation. Faithfulness alone on the vector cover would
not suffice. None of the quotient maps or the residual action is an input.
-/

@[expose] public section

noncomputable section
open Function Topology
namespace OneSided

/-- The identification of two quotient spaces with the same fibres. -/
theorem matching_quotients {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {p : X → Y} {q : X → Z} (hp : IsQuotientMap p)
    (hq : IsQuotientMap q) (h : ∀ x y, p x = p y ↔ q x = q y) :
    ∃ e : Y ≃ₜ Z, ∀ x, e (p x) = q x := by
  let e := q ∘ surjInv hp.surjective
  have he (x : X) : e (p x) = q x :=
    (h _ _).mp (surjInv_eq hp.surjective _)
  have qe : IsQuotientMap e := by
    apply IsQuotientMap.of_comp_isQuotientMap hp
    rwa [show e ∘ p = q from funext he]
  have inj : Injective e := by
    intro a b
    obtain ⟨x,rfl⟩ := hp.surjective a
    obtain ⟨y,rfl⟩ := hp.surjective b
    rw [he, he]
    exact (h x y).mpr
  exact ⟨(isHomeomorph_iff_isQuotientMap_injective.mpr ⟨qe,inj⟩).homeomorph e, he⟩

/-- A homeomorphism descends if it preserves the fibre relation both ways. -/
theorem descend_through_quotient {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {p : X → Y} (hp : IsQuotientMap p) (A : X ≃ₜ X)
    (ha : ∀ x y, p x = p y ↔ p (A x) = p (A y)) :
    ∃ e : Y ≃ₜ Y, ∀ x, e (p x) = p (A x) :=
  matching_quotients hp (hp.comp A.isQuotientMap) ha

variable {V Γ : Type*} [NormedAddCommGroup V] [Group Γ]

/-- A real vector space modulo the indicated additive subgroup. -/
abbrev RealTorus (Λ : Submodule ℤ V) := V ⧸ Λ.toAddSubgroup

/-- The projection written as a map so that no coercion hides its codomain. -/
def torusMk (Λ : Submodule ℤ V) : V → RealTorus Λ := QuotientAddGroup.mk

theorem torusMk_quotient (Λ : Submodule ℤ V) : IsQuotientMap (torusMk Λ) :=
  QuotientAddGroup.isQuotientMap_mk _

theorem torusMk_eq (Λ : Submodule ℤ V) (x y : V) :
    torusMk Λ x = torusMk Λ y ↔ x - y ∈ Λ :=
  QuotientAddGroup.eq_iff_sub_mem

variable [NormedSpace ℝ V]

/-- A free affine action with a specified subgroup acting by precisely the
translations of a given lattice. Discreteness and full rank are only
required later, when identifying the resulting space as a torus. -/
structure VectorDeck (N : Subgroup Γ) (Λ : Submodule ℤ V) where
  act : Γ → (V ≃ᵃ[ℝ] V)
  one : ∀ x, act 1 x = x
  mul : ∀ g h x, act (g * h) x = act g (act h x)
  free : ∀ g x, act g x = x → g = 1
  translation : ∀ g ∈ N, ∃ t ∈ Λ, ∀ x, act g x = t + x
  realize : ∀ t ∈ Λ, ∃ g ∈ N, ∀ x, act g x = t + x

namespace VectorDeck
variable {N : Subgroup Γ} {Λ : Submodule ℤ V} (D : VectorDeck N Λ)

theorem cancel {g h : Γ} {x : V} (he : D.act g x = D.act h x) : g = h := by
  have h' : D.act (h⁻¹ * g) x = x := by
    rw [D.mul,he,← D.mul,inv_mul_cancel,D.one]
  exact (inv_mul_eq_one.mp (D.free _ x h')).symm

theorem same_fibre (x y : V) :
    torusMk Λ x = torusMk Λ y ↔ ∃ g ∈ N, D.act g y = x := by
  rw [torusMk_eq]
  constructor
  · intro h
    obtain ⟨g,hg,hact⟩ := D.realize _ h
    exact ⟨g,hg,by rw [hact,sub_add_cancel]⟩
  · rintro ⟨g,hg,rfl⟩
    obtain ⟨t,ht,ha⟩ := D.translation g hg
    rwa [ha,add_sub_cancel_right]

variable [N.Normal]

theorem respect (g : Γ) {x y : V} (he : torusMk Λ x = torusMk Λ y) :
    torusMk Λ (D.act g x) = torusMk Λ (D.act g y) := by
  obtain ⟨n,hn,rfl⟩ := (D.same_fibre x y).mp he
  refine (D.same_fibre _ _).mpr ⟨g * n * g⁻¹, Subgroup.Normal.conj_mem n hn g, ?_⟩
  rw [← D.mul,inv_mul_cancel_right, D.mul]

theorem respect_iff (g : Γ) (x y : V) :
    torusMk Λ x = torusMk Λ y ↔ torusMk Λ (D.act g x) = torusMk Λ (D.act g y) := by
  refine ⟨D.respect g, fun h => ?_⟩
  have he := D.respect g⁻¹ h
  rwa [← D.mul, ← D.mul,inv_mul_cancel,D.one,D.one] at he

variable [FiniteDimensional ℝ V]

theorem descends (g : Γ) : ∃ e : RealTorus Λ ≃ₜ RealTorus Λ,
    ∀ x, e (torusMk Λ x) = torusMk Λ (D.act g x) :=
  descend_through_quotient (torusMk_quotient Λ) (AffineEquiv.toContinuousAffineEquiv (D.act g)).toHomeomorph (D.respect_iff g)

/-- The full action on the translation quotient before dividing out its kernel. -/
def onTorus : Γ →* (RealTorus Λ ≃ₜ RealTorus Λ) where
  toFun g := (D.descends g).choose
  map_one' := by
    apply Homeomorph.ext
    intro t
    obtain ⟨x,rfl⟩ := (torusMk_quotient Λ).surjective t
    rw [(D.descends 1).choose_spec,D.one]
    rfl
  map_mul' g h := by
    apply Homeomorph.ext
    intro t
    obtain ⟨x,rfl⟩ := (torusMk_quotient Λ).surjective t
    rw [Homeomorph.mul_apply, (D.descends _).choose_spec, (D.descends _).choose_spec,
      (D.descends _).choose_spec, D.mul]

@[simp] theorem onTorus_mk (g : Γ) (x : V) :
    D.onTorus g (torusMk Λ x) = torusMk Λ (D.act g x) :=
  (D.descends g).choose_spec x

/-- The stabilizer of *every* torus point in the original group is exactly N. -/
theorem fixes_iff (g : Γ) (t : RealTorus Λ) : D.onTorus g t = t ↔ g ∈ N := by
  obtain ⟨x,rfl⟩ := (torusMk_quotient Λ).surjective t
  rw [D.onTorus_mk,D.same_fibre]
  constructor
  · rintro ⟨n,hn,h⟩
    rwa [← D.cancel h]
  · exact fun h => ⟨g,h,rfl⟩

theorem kernel : D.onTorus.ker = N := by
  ext g
  rw [MonoidHom.mem_ker]
  refine ⟨fun hg => (D.fixes_iff g (torusMk Λ 0)).mp (by rw [hg]; rfl), fun hg => ?_⟩
  exact Homeomorph.ext fun t => (D.fixes_iff g t).mpr hg

/-- The residual group, acting by genuine self-homeomorphisms of the torus. -/
def residual : Γ ⧸ N →* (RealTorus Λ ≃ₜ RealTorus Λ) :=
  QuotientGroup.lift N D.onTorus D.kernel.ge

@[simp] theorem residual_mk (g : Γ) (x : V) :
    D.residual (QuotientGroup.mk g) (torusMk Λ x) = torusMk Λ (D.act g x) :=
  D.onTorus_mk g x

theorem residual_free (c : Γ ⧸ N) (t : RealTorus Λ) (he : D.residual c t = t) : c = 1 := by
  obtain ⟨g,rfl⟩ := (QuotientGroup.mk'_surjective N) c
  exact (QuotientGroup.eq_one_iff g).mpr ((D.fixes_iff g t).mp he)

theorem residual_affine (c : Γ ⧸ N) : ∃ a : V ≃ᵃ[ℝ] V,
    ∀ x, D.residual c (torusMk Λ x) = torusMk Λ (a x) := by
  obtain ⟨g,rfl⟩ := (QuotientGroup.mk'_surjective N) c
  exact ⟨D.act g, D.residual_mk g⟩

end VectorDeck
end OneSided
