module

public import OneSided.MalcevRepGraph

/-!
# The universal property of real Malcev completion

Let the image of a group homomorphism be a discrete uniform lattice,
with finite kernel. Every homomorphism into a simply connected nilpotent
target kills this kernel and extends uniquely to a continuous homomorphism.
-/

@[expose] public section
noncomputable section
namespace OneSided.LogCoordinates.GroupChart
open Function Set

variable {Γ G H V : Type*} [Group Γ] [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Q : GroupChart V H)

include Q in
theorem no_torsion (y : H) (hy : IsOfFinOrder y) : y = 1 := by
  obtain ⟨k,hk,he⟩ := hy.exists_pow_eq_one
  obtain ⟨v,hv⟩ := Q.Exp.surjective y
  have h0 : (k:ℝ) • v = 0 := Q.Exp.injective (by rw [Q.exp_pow,hv,he,Q.zero])
  have hz := (smul_eq_zero.mp h0).resolve_left (by exact_mod_cast hk.ne')
  rw [← hv,hz,Q.zero]

variable (i : Γ →* G) (hfin : Finite i.ker) (f : Γ →* H)

include Q hfin in
omit [TopologicalSpace G] in
theorem vanish_finite_kernel : i.ker ≤ f.ker := by
  intro g hg
  obtain ⟨k,hk,he⟩ := (isOfFinOrder_of_finite (⟨g,hg⟩ : i.ker)).exists_pow_eq_one
  apply Q.no_torsion
  apply isOfFinOrder_iff_pow_eq_one.mpr
  exact ⟨k,hk,by rw [← map_pow,show g ^ k = 1 from congrArg Subtype.val he,map_one]⟩

variable [FiniteDimensional ℝ V] [Group.IsNilpotent H] [IsTopologicalGroup H]
    (hd : IsDiscrete (i.range : Set G))
    (hk : ∃ K : Set G, IsCompact K ∧ ∀ y, ∃ n, ∃ x ∈ K, i n * x = y)

include Q hk in
theorem hom_ext (A B : G →ₜ* H) (heq : ∀ n, A (i n) = B (i n)) : A = B := by
  obtain ⟨K,hK,h⟩ := hk
  have hs := hK.image (show Continuous (fun x => (A x)⁻¹ * B x)
    from A.continuous.inv.mul B.continuous)
  ext x
  apply Q.equal_of_compact_powers _ _ hs
  intro k
  obtain ⟨n,z,hz,he⟩ := h (x^k)
  refine ⟨z,hz,?_⟩
  rw [← map_pow A, ← map_pow B, ← he, map_mul A, map_mul B]
  simp [heq, mul_assoc]

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [Group.IsNilpotent G] [IsTopologicalGroup G] (P : GroupChart W G)

include hfin hd hk in
theorem exists_extension :
    ∃ (F : G →ₜ* H) (L : W →L[ℝ] V), (∀ n, F (i n) = f n) ∧
      ∀ v, F (P.Exp v) = Q.Exp (L v) := by
  let q := QuotientGroup.mk' i.ker
  let e := QuotientGroup.quotientKerEquivRange i
  let g := QuotientGroup.lift i.ker f (Q.vanish_finite_kernel i hfin f)
  have hd' : IsDiscrete (i.range.subtype.range : Set G) :=
    hd.mono (by rintro _ ⟨n,rfl⟩; exact n.property)
  have hk' : ∃ K : Set G, IsCompact K ∧ ∀ y, ∃ n : i.range, ∃ x ∈ K,
      i.range.subtype n * x = y := by
    obtain ⟨K,hK,h⟩ := hk
    refine ⟨K,hK,fun y => ?_⟩
    obtain ⟨n,x,hx,hxy⟩ := h y
    exact ⟨⟨_,n,rfl⟩,x,hx,hxy⟩
  obtain ⟨F,L,hF,hL⟩ := P.extend_lattice_hom Q i.range.subtype
    (fun _ _ => Subtype.ext) hd' hk' (g.comp e.symm.toMonoidHom)
  refine ⟨F,L,?_,hL⟩
  intro n
  change F (i.range.subtype (e (q n))) = _
  rw [hF]
  change g (e.symm (e (q n))) = _
  rw [e.symm_apply_apply]
  rfl

include P Q hfin hd hk in
/-- Every homomorphism extends, with no hypotheses on its image. -/
theorem universal : ∃! F : G →ₜ* H, ∀ n, F (i n) = f n := by
  obtain ⟨F,_,hF,-⟩ := exists_extension Q i hfin f hd hk P
  exact ⟨F,hF,fun B hB => Q.hom_ext i hk B F (fun n => (hB n).trans (hF n).symm)⟩

end OneSided.LogCoordinates.GroupChart
