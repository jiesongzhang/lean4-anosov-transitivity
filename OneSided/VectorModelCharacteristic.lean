module

public import OneSided.VectorModelNormalizer
public import Mathlib.GroupTheory.Schreier

/-!
# A characteristic nilpotent subgroup of finite index

For a finite-index subgroup H, intersect all kernels of maps to the
finite quotient by the normal core of H. Finite generation makes this a
finite intersection. The result lies inside H and is invariant under
every automorphism, including the prescribed action of the dynamics.
-/

@[expose] public section
namespace OneSided
open Function Subgroup
namespace MalcevLattice
variable {Γ : Type*} [Group Γ] [Group.FG Γ]

theorem finite_hom (Q : Type*) [Group Q] [Finite Q] : Finite (Γ →* Q) := by
  obtain ⟨s,hs,hf⟩ := Group.fg_iff.mp (inferInstance : Group.FG Γ)
  have : Finite s := Set.finite_coe_iff.mpr hf
  apply Finite.of_injective (fun f : Γ →* Q => fun i : s => f i.val)
  intro f g h
  exact MonoidHom.eq_of_eqOn_dense hs fun x hx => congrFun h ⟨x,hx⟩

theorem characteristic_core (H : Subgroup Γ) [H.FiniteIndex] :
    ∃ N : Subgroup Γ, N ≤ H ∧ N.Characteristic ∧ N.FiniteIndex := by
  let Q := Γ ⧸ H.normalCore
  let N : Subgroup Γ := ⨅ f : Γ →* Q, f.ker
  have : Finite (Γ →* Q) := finite_hom Q
  refine ⟨N, ?_, ⟨?_⟩, finiteIndex_iInf fun f => inferInstance⟩
  · apply le_trans (iInf_le (fun f : Γ →* Q => f.ker) (QuotientGroup.mk' H.normalCore))
    rw [QuotientGroup.ker_mk']
    exact H.normalCore_le
  · intro e
    ext x
    change e x ∈ N ↔ x ∈ N
    simp only [N, Subgroup.mem_iInf, MonoidHom.mem_ker]
    constructor
    · intro h f
      simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
        using h (f.comp e.symm.toMonoidHom)
    · exact fun h f => h (f.comp e.toMonoidHom)

theorem characteristic_of_virtual (h : Group.IsVirtuallyNilpotent Γ) :
    ∃ N : Subgroup Γ, N.Characteristic ∧ N.FiniteIndex ∧ Group.FG N ∧ Group.IsNilpotent N := by
  obtain ⟨H,hH,hi⟩ := h
  obtain ⟨N,hn,hc,hf⟩ := characteristic_core H
  refine ⟨N,hc,hf,Subgroup.fg_of_index_ne_zero N, ?_⟩
  apply Subgroup.isNilpotent_of_ker_le_center (Subgroup.inclusion hn)
  intro x hx
  have he := MonoidHom.mem_ker.mp hx
  rw [Subgroup.inclusion_injective hn (he.trans (map_one (Subgroup.inclusion hn)).symm)]
  exact Subgroup.one_mem _

omit [Group.FG Γ] in
theorem characteristic_mem (N : Subgroup Γ) [N.Characteristic] (θ : Γ ≃* Γ) (g : Γ) :
    θ g ∈ N ↔ g ∈ N := by
  change g ∈ N.comap θ.toMonoidHom ↔ _
  rw [(inferInstance : N.Characteristic).fixed θ]

end MalcevLattice
end OneSided
