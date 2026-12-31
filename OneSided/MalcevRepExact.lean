module

public import OneSided.MalcevRepImage

/-!
# Exactness of real Malcev completion

For a pair of discrete homomorphisms with image equal to kernel,
the induced continuous homomorphisms of real completions also have
image equal to kernel. The proof uses a subchart on the real kernel
and the cocompactness of the discrete kernel there.
-/

@[expose] public section
noncomputable section
namespace OneSided.RealCompletion
open Set Function LogCoordinates

variable {Γ Δ Λ : Type*} [Group Γ] [Group Δ] [Group Λ]
    (C : RealCompletion Γ) (D : RealCompletion Δ) (E : RealCompletion Λ)
    (g : Λ →* Γ) (f : Γ →* Δ)

theorem map_exact (he : g.range = f.ker) (x : C.G) :
    C.map D f x = 1 ↔ ∃ y : E.G, E.map C g y = x := by
  let F := C.map D f
  let K := F.toMonoidHom.ker
  have hr : GroupChart.Rooted K := by
    intro y hy
    change F (y*y) = 1 at hy
    change F y = 1
    rw [map_mul] at hy
    exact D.chart.sq_inj _ _ (hy.trans (one_mul 1).symm)
  have : T2Space D.G := D.chart.Exp.symm.isEmbedding.t2Space
  have hc : IsClosed (K : Set C.G) := isClosed_eq F.continuous continuous_const
  obtain ⟨d,⟨P⟩⟩ := C.chart.subchart hr hc
  have hmem (a : Λ) : (C.i.comp g) a ∈ K := by
    change C.map D f (C.i (g a)) = 1
    have ha : g a ∈ f.ker := he ▸ (show g a ∈ g.range from ⟨a,rfl⟩)
    rw [C.map_apply,MonoidHom.mem_ker.mp ha,map_one]
  let j := (C.i.comp g).codRestrict K hmem

  have hk : ∃ B : Set K, IsCompact B ∧ ∀ y, ∃ a, ∃ z ∈ B, j a * z = y := by
    obtain ⟨B,hB,hb⟩ := C.ker_cover D f
    refine ⟨Subtype.val ⁻¹' B,hc.isClosedEmbedding_subtypeVal.isCompact_preimage hB,?_⟩
    intro y
    obtain ⟨a,z,hz,ha⟩ := hb y.val y.property
    have : a.val ∈ g.range := he.symm ▸ a.property
    obtain ⟨t,ht⟩ := this
    refine ⟨t,(j t)⁻¹ * y,?_,mul_inv_cancel_left _ _⟩
    change (C.i (g t))⁻¹ * y.val ∈ B
    rw [ht,← ha,inv_mul_cancel_left]
    exact hz
  let incl : K →ₜ* C.G := ⟨K.subtype,continuous_subtype_val⟩
  have ee : E.map C g = incl.comp (E.extend P j) := by
    apply E.ext C
    intro a
    change _ = incl (E.extend P j (E.i a))
    rw [E.map_apply,E.extend_apply]
    rfl
  rw [ee]
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := E.extend_surjective P j hk ⟨x,hx⟩
    exact ⟨y,congrArg Subtype.val hy⟩
  · rintro ⟨y,rfl⟩
    exact (E.extend P j y).property

theorem range_map_eq_ker (he : g.range = f.ker) :
    (E.map C g).toMonoidHom.range = (C.map D f).toMonoidHom.ker := by
  ext x
  exact (C.map_exact D E g f he x).symm

end OneSided.RealCompletion
