module

public import OneSided.SpectrumBridgeAbelian
public import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# A characteristic integer lattice in a virtually abelian group

The finite factors in the structure theorem are discarded before
passing to a characteristic core. The core then embeds in a free
abelian group, hence has an integral basis.
-/

@[expose] public section
noncomputable section
open Function
namespace OneSided.SpectrumBridge.Integer

theorem basis_of_embedding {H : Type*} [Group H] [Group.FG H] {ι : Type*} [Fintype ι]
    (f : H →* (ι → Multiplicative ℤ)) (hf : Injective f) :
    ∃ d : ℕ, Nonempty (Additive H ≃+ (Fin d → ℤ)) := by
  let _ : CommGroup H := MonoidHom.commGroupOfInjective f hf
  let g : Additive H →+ (ι → ℤ) :=
    ((AddEquiv.piAdditive (fun _ : ι => Multiplicative ℤ)).toAddMonoidHom.comp f.toAdditive)
  have hg : Injective g := by
    intro x y h
    exact Additive.toMul.injective (hf (funext fun i => Multiplicative.toAdd.injective (congrFun h i)))
  have : Module.IsTorsionFree ℤ (Additive H) :=
    hg.moduleIsTorsionFree _ (fun r m => map_zsmul g r m)
  have : Module.Finite ℤ (Additive H) := Module.Finite.iff_addGroup_fg.mpr inferInstance
  exact ⟨_,⟨(Module.finBasis ℤ (Additive H)).equivFun.toAddEquiv⟩⟩

variable {Γ : Type*} [Group Γ] [Group.FG Γ]

theorem free_core (H : Subgroup Γ) [H.FiniteIndex] [IsMulCommutative H] :
    ∃ N : Subgroup Γ, N.Characteristic ∧ N.FiniteIndex ∧
      ∃ d : ℕ, Nonempty (Additive N ≃+ (Fin d → ℤ)) := by
  let _ : CommGroup H := { H.toGroup with mul_comm := mul_comm' }
  have : Group.FG H := Subgroup.fg_of_index_ne_zero H
  obtain ⟨ι,j,fι,fj,p,hp,e,⟨E⟩⟩ := CommGroup.equiv_free_prod_prod_multiplicative_zmod H
  have (i : ι) : NeZero (p i ^ e i) := ⟨pow_ne_zero _ (hp i).ne_zero⟩
  let a := (MonoidHom.fst _ _).comp E.toMonoidHom
  let b := (MonoidHom.snd _ _).comp E.toMonoidHom
  let K := b.ker
  have : K.FiniteIndex := Subgroup.finiteIndex_ker b
  have : (K.map H.subtype).FiniteIndex :=
    ⟨by rw [Subgroup.index_map_subtype]; exact mul_ne_zero Subgroup.index_ne_zero Subgroup.index_ne_zero⟩
  obtain ⟨N,hn,hc,hf⟩ := MalcevLattice.characteristic_core (K.map H.subtype)
  refine ⟨N,hc,hf,?_⟩
  have hle : N ≤ H := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := hn hx
    exact y.property
  let i := Subgroup.inclusion hle
  have hi (x : N) : b (i x) = 1 := by
    obtain ⟨y,hy,he⟩ := hn x.property
    rw [show i x = y from Subtype.ext he.symm]
    exact MonoidHom.mem_ker.mp hy
  have : Group.FG N := Subgroup.fg_of_index_ne_zero N
  apply basis_of_embedding (a.comp i)
  intro x y hxy
  exact Subgroup.inclusion_injective hle
    (E.injective (Prod.ext hxy ((hi x).trans (hi y).symm)))

end OneSided.SpectrumBridge.Integer
