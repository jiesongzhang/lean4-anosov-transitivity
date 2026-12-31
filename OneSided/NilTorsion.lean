module

public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Torsion
import Mathlib.GroupTheory.Transfer
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Schreier

/-!
# Removing the finite torsion subgroup before taking Mal'cev coordinates

Induct on the nilpotency class. The preimage of the torsion subgroup in the
central quotient is central-by-finite. On that preimage the transfer to its
center is the power map of exponent the index of the center.
-/

public section

namespace OneSided

open Subgroup
open scoped IsMulCommutative

private theorem image_torsion {G H : Type*} [Group G] [Group H] (φ : G →* H)
    {g : G} (hg : IsOfFinOrder g) : IsOfFinOrder (φ g) := by
  obtain ⟨n, hn, he⟩ := hg.exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by rw [← map_pow, he, map_one]⟩

private theorem torsion_subtype {G : Type*} [Group G] {H : Subgroup G} (x : H) :
    IsOfFinOrder x ↔ IsOfFinOrder (x : G) := by
  refine ⟨image_torsion H.subtype, fun hx ↦ ?_⟩
  obtain ⟨n, hn, he⟩ := hx.exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, Subtype.ext (by simpa using he)⟩

private theorem finite_nil_torsion {G : Type*} [Group G] [Group.IsNilpotent G] :
    Group.FG G → IsMulTorsion G → Finite G := by
  refine Group.nilpotent_center_quotient_ind (P := fun G _ _ ↦ Group.FG G → IsMulTorsion G → Finite G) G ?_ ?_
  · exact fun _ _ _ _ _ ↦ inferInstance
  · intro G _ _ ih hfg ht
    have : Finite (G ⧸ center G) := ih inferInstance (by
      intro x
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (center G) x
      exact image_torsion _ (ht y))
    have : (center G).FiniteIndex := finiteIndex_iff_finite_quotient.mpr inferInstance
    have : Group.FG (center G) := Subgroup.fg_of_index_ne_zero (center G)
    have : Finite (center G) :=
      CommGroup.finite_of_fg_isMulTorsion _ (fun z ↦ (torsion_subtype z).mpr (ht z))
    exact Finite.of_subgroup_quotient (H := center G)

private theorem centralByFinite_torsion (G : Type*) [Group G] [(center G).FiniteIndex] :
    ∃ K : Subgroup G, ∀ x : G, x ∈ K ↔ IsOfFinOrder x := by
  refine ⟨(CommGroup.torsion (center G)).comap (MonoidHom.transferCenterPow G), fun x ↦ ?_⟩
  rw [mem_comap, CommGroup.mem_torsion, torsion_subtype, MonoidHom.transferCenterPow_apply]
  exact ⟨fun h ↦ h.of_pow (center G).index_ne_zero, fun h ↦ h.pow⟩

private theorem finite_torsion_subgroup {G : Type*} [Group G] [Group.IsNilpotent G] :
    (∀ H : Subgroup G, Group.FG H) →
    ∃ K : Subgroup G, Finite K ∧ ∀ x : G, x ∈ K ↔ IsOfFinOrder x := by
  refine Group.nilpotent_center_quotient_ind (P := fun G _ _ ↦
    (∀ H : Subgroup G, Group.FG H) →
    ∃ K : Subgroup G, Finite K ∧ ∀ x : G, x ∈ K ↔ IsOfFinOrder x) G ?_ ?_
  · intro G _ _ _
    exact ⟨⊤, inferInstance, fun x ↦ ⟨fun _ ↦ by rw [Subsingleton.elim x 1]; exact .one,
      fun _ ↦ mem_top x⟩⟩
  · intro G _ _ ih hall
    let q := QuotientGroup.mk' (center G)
    have hfg (B : Subgroup (G ⧸ center G)) : Group.FG B := by
      have := hall (B.comap q)
      let φ : B.comap q →* B := (q.comp (B.comap q).subtype).codRestrict B (fun z ↦ z.property)
      apply Group.fg_of_surjective (f := φ)
      intro z
      obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective (center G) z.val
      exact ⟨⟨x, show q x ∈ B from hx.symm ▸ z.property⟩, Subtype.ext hx⟩
    obtain ⟨A, hA, hm⟩ := ih hfg
    let H := A.comap q
    let φ : H →* A := (q.comp H.subtype).codRestrict A (fun z ↦ z.property)
    have hker : φ.ker ≤ center H := by
      intro z hz
      have hz' : q z = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hz)
      have hz'' : (z : G) ∈ center G := QuotientGroup.eq_one_iff _ |>.mp hz'
      exact mem_center_iff.mpr fun y ↦ Subtype.ext (mem_center_iff.mp hz'' y)
    have : (center H).FiniteIndex := Subgroup.finiteIndex_of_le hker
    obtain ⟨T, hT⟩ := centralByFinite_torsion H
    let K := T.map H.subtype
    have he (x : G) : x ∈ K ↔ IsOfFinOrder x := by
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact (torsion_subtype z).mp ((hT z).mp hz)
      · intro hx
        have hxH : x ∈ H := (hm _).mpr (image_torsion q hx)
        exact ⟨⟨x, hxH⟩, (hT _).mpr ((torsion_subtype _).mpr hx), rfl⟩
    exact ⟨K, finite_nil_torsion (hall K)
      (fun z ↦ (torsion_subtype z).mpr ((he _).mp z.property)), he⟩

/-- A finite normal subgroup with a torsion-free quotient.
The subgroup generation input is available for finitely generated nilpotent groups. -/
theorem nil_torsion_quotient {Γ : Type*} [Group Γ] [Group.FG Γ] [Group.IsNilpotent Γ]
    (hall : ∀ H : Subgroup Γ, Group.FG H) :
    ∃ (K : Subgroup Γ) (_ : K.Normal), Finite K ∧ ∀ a : Γ ⧸ K, IsOfFinOrder a → a = 1 := by
  obtain ⟨K, hfin, he⟩ := finite_torsion_subgroup hall
  have hn : K.Normal := ⟨fun x hx g ↦ (he _).mpr
    (image_torsion (MulAut.conj g).toMonoidHom ((he x).mp hx))⟩
  refine ⟨K, hn, hfin, fun a ha ↦ ?_⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective K a
  obtain ⟨n, hn', hp⟩ := ha.exists_pow_eq_one
  rw [← map_pow] at hp
  exact (QuotientGroup.eq_one_iff _).mpr ((he _).mpr
    (((he _).mp ((QuotientGroup.eq_one_iff _).mp hp)).of_pow hn'.ne'))

end OneSided
