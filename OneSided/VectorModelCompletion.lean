module

public import OneSided.VectorModelGraph
public import OneSided.VectorModelSubgroup

/-!
# A discrete representation suffices for a uniform completion

Restrict exponential coordinates to the connected hull of the image.
This keeps exactly the original kernel and makes the image cocompact.
-/

@[expose] public section
noncomputable section
namespace OneSided.LogCoordinates.GroupChart
open Function Module Set

variable {G W Γ : Type*} [Group G] [TopologicalSpace G] [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] [Group Γ] (P : GroupChart W G)
    {K : Subgroup G}

include P in
theorem subchart (r : Rooted K) (hc : IsClosed (K : Set G)) :
    ∃ d : ℕ, Nonempty (GroupChart (Fin d → ℝ) K) := by
  let _ := P.lieRing
  let _ := P.lieAlgebra
  let U := P.logSpace K r hc
  let e := (finBasis ℝ U).equivFunL
  let j : U ≃ₜ K := P.Exp.subtype (p := fun x => x ∈ U) (q := fun x => x ∈ K) (fun _ => Iff.rfl)
  let T : P.toExponential.Slice K.subtype (Fin (finrank ℝ U) → ℝ) :=
    { Exp := e.symm.toHomeomorph.trans j
      j := U.subtype.comp e.symm.toLinearEquiv.toLinearMap
      inj := K.subtype_injective
      log_exp := fun v => P.Exp.symm_apply_apply (e.symm v).val }
  refine ⟨_,⟨⟨T.Exp,T.exp_zero,?_,T.smooth⟩⟩⟩
  intro v s t
  apply K.subtype_injective
  rw [map_mul, ← T.exp_j, ← T.exp_j, ← T.exp_j, map_smul T.j, map_smul T.j, map_smul T.j]
  exact P.line _ _ _

variable [IsTopologicalGroup G] [Group.IsNilpotent G]

include P in
theorem discrete_completion (i : Γ →* G) (hd : IsDiscrete (i.range : Set G)) :
    ∃ (K : Subgroup G) (d : ℕ) (_ : GroupChart (Fin d → ℝ) K) (j : Γ →* K),
      j.ker = i.ker ∧ IsDiscrete (j.range : Set K) ∧
      ∃ C : Set K, IsCompact C ∧ ∀ y, ∃ n, ∃ x ∈ C, j n * x = y := by
  obtain ⟨K,r,hc,⟨C,hC,hs,hr⟩,hl⟩ := P.hull hd
  obtain ⟨d,⟨J⟩⟩ := P.subchart r hc
  let j := i.codRestrict K (fun n => hl ⟨n,rfl⟩)
  refine ⟨K,d,J,j,?_,?_,Subtype.val ⁻¹' C, hc.isClosedEmbedding_subtypeVal.isCompact_preimage hC,?_⟩
  · ext n
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  · apply (hd.preimage (f := (Subtype.val : K → G)) continuous_subtype_val.continuousOn
      Subtype.val_injective).mono
    rintro _ ⟨n,rfl⟩
    exact ⟨n,rfl⟩
  · intro y
    obtain ⟨_,⟨n,rfl⟩,x,hx,he⟩ := hr y.val y.property
    exact ⟨n,⟨x,hs hx⟩,hx,Subtype.ext he⟩

end OneSided.LogCoordinates.GroupChart
