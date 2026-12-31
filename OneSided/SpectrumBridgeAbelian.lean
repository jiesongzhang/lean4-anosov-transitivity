module

public import OneSided.SpectrumBridgeInteger

/-!
# The abelian completion from an integral basis

The closed unit cube supplies compact representatives, and bounded
integer boxes give the properness of the lattice map.
-/

@[expose] public section
noncomputable section
open Function Set
namespace OneSided.SpectrumBridge.Integer

variable {d : ℕ} {Γ : Type*} [Group Γ] {N : Subgroup Γ}
    (e : Additive N ≃+ (Fin d → ℤ))

def embed : N →* Multiplicative (Fin d → ℝ) where
  toFun n := Multiplicative.ofAdd (cast (e (Additive.ofMul n)))
  map_one' := by
    change Multiplicative.ofAdd (cast (e 0)) = 1
    rw [map_zero]
    exact congrArg Multiplicative.ofAdd (show cast (0:Fin d → ℤ) = 0 by ext; simp [cast])
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    change cast (e (Additive.ofMul x + Additive.ofMul y)) = _ + _
    rw [map_add]
    change _ = cast (e (Additive.ofMul x)) + cast (e (Additive.ofMul y))
    ext
    simp [cast]

theorem embed_injective : Injective (embed e) := by
  intro x y h
  exact Additive.ofMul.injective (e.injective (cast_injective (Multiplicative.ofAdd.injective h)))

theorem embed_proper (K : Set (Multiplicative (Fin d → ℝ))) (hK : IsCompact K) :
    (embed e ⁻¹' K).Finite := by
  obtain ⟨D,hD⟩ := (hK.image Homeomorph.ofAdd.symm.continuous).isBounded.exists_norm_le
  obtain ⟨L,hL⟩ := exists_int_gt D
  have hf := Set.Finite.pi' fun _ : Fin d => Set.finite_Icc (-L) L
  apply Set.Finite.of_injOn (f := fun x : N => e (Additive.ofMul x))
    _ (e.injective.comp Additive.ofMul.injective).injOn hf
  intro x hx i
  have hh : ‖cast (e (Additive.ofMul x))‖ ≤ D :=
    hD _ (mem_image_of_mem Homeomorph.ofAdd.symm (show embed e x ∈ K from hx))
  have hb := (norm_le_pi_norm _ i).trans (hh.trans hL.le)
  rw [Real.norm_eq_abs] at hb
  unfold cast at hb
  rw [Set.mem_Icc]
  exact_mod_cast abs_le.mp hb


theorem embed_compact : ∃ K : Set (Multiplicative (Fin d → ℝ)), IsCompact K ∧
    ∀ y, ∃ n, ∃ x ∈ K, embed e n * x = y := by
  refine ⟨Homeomorph.ofAdd '' (Icc (0 : Fin d → ℝ) 1),
    isCompact_Icc.image Homeomorph.ofAdd.continuous,fun y => ?_⟩
  let z : Fin d → ℤ := fun i => ⌊y.toAdd i⌋
  let x : Fin d → ℝ := fun i => Int.fract (y.toAdd i)
  refine ⟨(e.symm z).toMul,Multiplicative.ofAdd x,⟨x,⟨fun _ => Int.fract_nonneg _,
    fun _ => (Int.fract_lt_one _).le⟩,rfl⟩,?_⟩
  apply Multiplicative.toAdd.injective
  change cast (e (e.symm z)) + x = y.toAdd
  rw [e.apply_symm_apply]
  exact funext fun i => Int.floor_add_fract (y.toAdd i)

def model : MalcevLattice N (Multiplicative (Fin d → ℝ)) where
  i := embed e
  injective := embed_injective e
  proper := embed_proper e
  compact := embed_compact e
  extend a := extension ((e.symm.trans a.toAdditive).trans e)
  extends_on a n := by
    apply Multiplicative.toAdd.injective
    change realMap _ (cast (e (Additive.ofMul n))) = cast (e (Additive.ofMul (a n)))
    rw [realMap_cast,AddEquiv.trans_apply,AddEquiv.trans_apply,e.symm_apply_apply]
    rfl
  unique := (chart d).extensions_unique _ (embed_compact e)

end OneSided.SpectrumBridge.Integer
