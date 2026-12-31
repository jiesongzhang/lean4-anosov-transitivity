module

public import OneSided.BundleHolderLineFixed

/-!
# Elimination of linear holonomy in stable rank one

Project an integral fixed direction to the forward bounded subspace.
Its projection is nonzero, since the backward bounded subspace contains
no nonzero integer point. It therefore spans the line. The linear part
acts identically on that line, so its difference from the identity maps
the whole lattice into the backward bounded subspace, hence to zero.
-/

@[expose] public section
open Function Module
namespace OneSided

namespace TorusLine
variable {n : ℕ} {A B : RealCoords n ≃L[ℝ] RealCoords n}

theorem fixed_on_line (hA : LiftHyperbolic A.toLinearEquiv.toLinearMap)
    (hi : ∀ x, IntegerPoint (A x) ↔ IntegerPoint x) {m : ℕ} (hm : 0 < m)
    (hc : ∀ x, B (A^[m] x) = A^[m] (B x)) (hd : finrank ℝ (bounded A) ≤ 1)
    {w : RealCoords n} (hw : IntegerPoint w) (hne : w ≠ 0) (he : B w = w)
    {t : RealCoords n} (ht : t ∈ bounded A) : B t = t := by
  obtain ⟨s,hs,u,hu,rfl⟩ := split hA w
  have hs' : s ≠ 0 := by
    intro hz
    rw [hz,zero_add] at hw hne
    exact hne (integer_backward_zero hA hi hw hu)
  have hB : B s = s := by
    apply sub_eq_zero.mp
    apply two_sided_zero hA ((bounded A).sub_mem (map_bounded hm hc hs) hs)
    rw [map_add] at he
    have eq : B s - s = u - B u := by
      calc
        _ = (B s + B u) - s - B u := by abel
        _ = _ := by rw [he]; abel
    rw [eq]
    exact (bounded A.symm).sub_mem hu (map_bounded hm (commute_inverse hc) hu)
  let z : bounded A := ⟨s,hs⟩
  have hz : z ≠ 0 := fun h => hs' (congrArg Subtype.val h)
  have : Nontrivial (bounded A) := ⟨z,0,hz⟩
  have hdim : finrank ℝ (bounded A) = 1 := le_antisymm hd finrank_pos
  obtain ⟨a,ha⟩ := (finrank_eq_one_iff_of_ne_zero' z hz).mp hdim ⟨t,ht⟩
  have hat : a • s = t := congrArg Subtype.val ha
  rw [← hat,map_smul,hB]

theorem trivial_linear (hA : LiftHyperbolic A.toLinearEquiv.toLinearMap)
    (hi : ∀ x, IntegerPoint (A x) ↔ IntegerPoint x)
    (hB : ∀ x, IntegerPoint (B x) ↔ IntegerPoint x)
    {k m : ℕ} (hk : 0 < k) (hm : 0 < m) (h : ∀ x, B^[k] x = x)
    (hc : ∀ x, B (A^[m] x) = A^[m] (B x)) (hd : finrank ℝ (bounded A) ≤ 1)
    {v : RealCoords n} (hv : ∀ x, B x + v ≠ x) (x : RealCoords n) : B x = x := by
  obtain ⟨w,hw,hne,he⟩ := integer_fixed hB hk h hv
  suffices B.toLinearEquiv.toLinearMap = LinearMap.id from LinearMap.congr_fun this x
  apply linear_eq_of_lattice
  intro y hy
  change B y = y
  apply sub_eq_zero.mp
  apply integer_backward_zero hA hi (integer_sub ((hB y).mpr hy) hy)
  obtain ⟨s,hs,u,hu,rfl⟩ := split hA y
  rw [map_add,fixed_on_line hA hi hm hc hd hw hne he hs,add_sub_add_left_eq_sub]
  exact (bounded A.symm).sub_mem (map_bounded hm (commute_inverse hc) hu) hu

end TorusLine

namespace TorusClassification

variable {n : ℕ} {M Δ : Type*} [TopologicalSpace M] [Group Δ] {r : ℝ}
    {f : M → M} (C : TorusClassification f n Δ r)

theorem translations_of_rank_le_one (hd : finrank ℝ (TorusLine.bounded C.lift) ≤ 1) (g : Δ) :
    ∃ v : RealCoords n, ∀ x : RealCoords n, C.action g (modOne x) = modOne (x + v) := by
  by_cases hg : g = 1
  · exact ⟨0,fun x => by simp [hg]⟩
  obtain ⟨B,v,k,m,hk,hm,hB,he,h,hc⟩ := C.holonomy g
  have hv (x : RealCoords n) : B x + v ≠ x := by
    intro hx
    exact hg (C.free g (modOne x) (by rw [he,hx]))
  have ht := TorusLine.trivial_linear C.hyperbolic C.integral hB hk hm h hc hd hv
  exact ⟨v,fun x => by rw [he,ht]⟩

end TorusClassification
end OneSided
