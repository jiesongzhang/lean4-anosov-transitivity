module

public import OneSided.MalcevRepUniversal
public import OneSided.MalcevRep

/-!
# Functoriality of real Malcev completion

A completion has a finite-kernel map from the original group, with
discrete and cocompact image. No extra extension or uniqueness data are
required. Group homomorphisms act covariantly on completions, and two
completions of one group are canonically isomorphic over that group.
-/

@[expose] public section
noncomputable section
namespace OneSided
open Set Function LogCoordinates

/-- A real Malcev completion, allowing finite torsion in the source. -/
structure RealCompletion (Γ : Type*) [Group Γ] where
  G : Type
  [group : Group G]
  [topology : TopologicalSpace G]
  [topGroup : IsTopologicalGroup G]
  [nilpotent : Group.IsNilpotent G]
  d : ℕ
  chart : GroupChart (RealCoords d) G
  i : Γ →* G
  finite : Finite i.ker
  discrete : IsDiscrete (i.range : Set G)
  cover : ∃ K : Set G, IsCompact K ∧ ∀ y, ∃ n, ∃ x ∈ K, i n * x = y

namespace RealCompletion
attribute [instance] group topology topGroup nilpotent

/-- Finitely generated nilpotent groups admit a real completion. -/
theorem exists_completion (Γ : Type) [Group Γ] [Group.FG Γ] [Group.IsNilpotent Γ] :
    Nonempty (RealCompletion Γ) := by
  obtain ⟨G,_,_,_,_,d,P,i,hf,hd,hc⟩ := malcevCompletion Γ
  exact ⟨⟨G,d,P,i,hf,hd,hc⟩⟩

variable {Γ Δ Λ : Type*} [Group Γ] [Group Δ] [Group Λ] (C : RealCompletion Γ)
    (D : RealCompletion Δ) (E : RealCompletion Λ)

theorem mem_kernel_iff (g : Γ) : g ∈ C.i.ker ↔ IsOfFinOrder g := by
  constructor
  · intro h
    have := C.finite
    obtain ⟨n,hn,he⟩ := (isOfFinOrder_of_finite (⟨g,h⟩ : C.i.ker)).exists_pow_eq_one
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,congrArg Subtype.val he⟩
  · intro h
    obtain ⟨n,hn,he⟩ := h.exists_pow_eq_one
    apply C.chart.no_torsion
    exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n,hn,by rw [← map_pow,he,map_one]⟩

theorem injective (ht : ∀ g : Γ, IsOfFinOrder g → g = 1) : Injective C.i :=
  (MonoidHom.ker_eq_bot_iff C.i).mp (bot_unique fun g hg =>
    Subgroup.mem_bot.mpr (ht g ((C.mem_kernel_iff g).mp hg)))

section
variable {H V : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [Group.IsNilpotent H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (Q : GroupChart V H) (f : Γ →* H)

include Q in
theorem universal : ∃! F : C.G →ₜ* H, ∀ g, F (C.i g) = f g :=
  Q.universal C.i C.finite f C.discrete C.cover C.chart

/-- Extend a homomorphism into any nilpotent target with exponential chart. -/
def extend : C.G →ₜ* H := (C.universal Q f).choose

@[simp] theorem extend_apply (g : Γ) : C.extend Q f (C.i g) = f g :=
  (C.universal Q f).choose_spec.1 g

theorem extension_linear : ∃ L : RealCoords C.d →L[ℝ] V, ∀ v,
    C.extend Q f (C.chart.Exp v) = Q.Exp (L v) := by
  obtain ⟨F,L,hF,hL⟩ := Q.exists_extension C.i C.finite f C.discrete C.cover C.chart
  have he : F = C.extend Q f := (C.universal Q f).choose_spec.2 F hF
  exact ⟨L,he ▸ hL⟩

end

/-- An arbitrary homomorphism of discrete groups acts on chosen completions. -/
def map (f : Γ →* Δ) : C.G →ₜ* D.G := C.extend D.chart (D.i.comp f)

@[simp] theorem map_apply (f : Γ →* Δ) (g : Γ) :
    C.map D f (C.i g) = D.i (f g) := C.extend_apply D.chart (D.i.comp f) g

theorem ext (A B : C.G →ₜ* D.G) (h : ∀ g, A (C.i g) = B (C.i g)) : A = B :=
  D.chart.hom_ext C.i C.cover A B h

theorem map_id : C.map C (MonoidHom.id Γ) = ContinuousMonoidHom.id C.G :=
  C.ext C _ _ (fun g => C.map_apply C _ g)

theorem map_comp (f : Γ →* Δ) (g : Δ →* Λ) :
    C.map E (g.comp f) = (D.map E g).comp (C.map D f) := by
  apply C.ext E
  intro x
  change _ = D.map E g (C.map D f (C.i x))
  rw [C.map_apply,C.map_apply,D.map_apply]
  rfl

theorem left_inverse (e : Γ ≃* Δ) :
    LeftInverse (D.map C e.symm.toMonoidHom) (C.map D e.toMonoidHom) := by
  have he : (D.map C e.symm.toMonoidHom).comp (C.map D e.toMonoidHom) =
      ContinuousMonoidHom.id C.G := by
    apply C.ext C
    intro x
    change D.map C _ (C.map D _ (C.i x)) = C.i x
    rw [C.map_apply,D.map_apply]
    exact congrArg C.i (e.symm_apply_apply x)
  exact fun x => DFunLike.congr_fun he x

/-- The canonical continuous isomorphism induced by an isomorphism of
discrete groups. Taking the identity compares arbitrary completions. -/
def equiv (e : Γ ≃* Δ) : C.G ≃ₜ* D.G where
  toFun := C.map D e.toMonoidHom
  invFun := D.map C e.symm.toMonoidHom
  left_inv := C.left_inverse D e
  right_inv := D.left_inverse C e.symm
  map_mul' := map_mul _
  continuous_toFun := (C.map D e.toMonoidHom).continuous
  continuous_invFun := (D.map C e.symm.toMonoidHom).continuous

@[simp] theorem equiv_apply (e : Γ ≃* Δ) (g : Γ) :
    C.equiv D e (C.i g) = D.i (e g) := C.map_apply D _ _

theorem equiv_unique (e : Γ ≃* Δ) (A : C.G ≃ₜ* D.G) (h : ∀ g, A (C.i g) = D.i (e g)) :
    A = C.equiv D e := by
  have he := C.ext D (A : C.G →ₜ* D.G) (C.map D e.toMonoidHom)
    (fun g => (h g).trans (C.equiv_apply D e g).symm)
  exact ContinuousMulEquiv.ext (fun x => DFunLike.congr_fun he x)

end RealCompletion
end OneSided
