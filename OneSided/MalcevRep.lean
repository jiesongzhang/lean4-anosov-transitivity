module

public import OneSided.MalcevRepChart
public import OneSided.NilCyclic
public import OneSided.NilTorsion
public import OneSided.DiscreteRepresentation
public import OAI.Probability.CriticalPercolation.Nilpotent.NilpotentSubgroupFG

/-!
# Real Malcev representation of finitely generated nilpotent groups

Pass to the quotient by the finite torsion subgroup. An isolated central
cyclic series gives a triangular polynomial multiplication on integer
coordinates. Extending the same formulas to the reals and differentiating
polynomial powers gives the global exponential chart. The initial
subgroup is the integer grid in the triangular coordinates.

The imported OAI result supplies only finite generation of subgroups.
-/

@[expose] public section
noncomputable section
namespace OneSided
open Function Set

namespace MalcevRep

variable {Γ : Type*} [Group Γ] [Group.FG Γ] [Group.IsNilpotent Γ]

theorem coordinates (ht : ∀ g : Γ, IsOfFinOrder g → g = 1) :
    Nonempty (Coordinates (⊤ : Subgroup Γ)) := by
  apply nil_cyclic_induction (OAI.CriticalPercolation.nilpotent_subgroup_fg Γ) ht
    (fun H => Nonempty (Coordinates H)) ⟨Coordinates.bot _⟩
  rintro H K hH _ ⟨C⟩ x hc hi hk
  exact ⟨C.extend x hc hi hk⟩

theorem representation :
    ∃ (d : ℕ) (M : RealLaw d) (i : Γ →* Point M),
      Finite i.ker ∧ IsDiscrete (i.range : Set (Point M)) := by
  obtain ⟨K,hK,hfin,ht⟩ := nil_torsion_quotient (OAI.CriticalPercolation.nilpotent_subgroup_fg Γ)
  obtain ⟨C⟩ := coordinates ht
  let q := QuotientGroup.mk' K
  let i := C.embed.comp q
  have hk : i.ker = K := by
    ext g
    change C.embed (q g) = 1 ↔ g ∈ K
    rw [← map_one C.embed,C.embed_injective.eq_iff]
    exact QuotientGroup.eq_one_iff _
  exact ⟨C.d,C.realLaw,i, by rw [hk]; exact hfin,
    C.embed_discrete.mono (fun _ ⟨g,hg⟩ => ⟨q g,hg⟩)⟩

end MalcevRep

theorem discreteRepresentation : DiscreteRepresentationTheorem := by
  intro Γ _ _ _
  obtain ⟨d,M,i,hk,hi⟩ := MalcevRep.representation (Γ := Γ)
  exact ⟨MalcevRep.Point M,inferInstance,inferInstance,inferInstance,inferInstance,
    d,M.chart,i,hk,hi⟩

theorem malcevCompletion : CompletionTheorem := discreteRepresentation.completion

end OneSided
