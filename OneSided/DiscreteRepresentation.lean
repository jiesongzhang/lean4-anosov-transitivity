module

public import OneSided.GroupInputs
public import OneSided.VectorModelCompletion

/-!
# Only a discrete representation is needed

This isolates a weaker form of the remaining nilpotent group input.
No cocompactness, injectivity or extension theorem is assumed.
-/

@[expose] public section
open Set
namespace OneSided

def DiscreteRepresentationTheorem : Prop :=
  ∀ (Γ : Type) [Group Γ] [Group.FG Γ] [Group.IsNilpotent Γ],
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : Group.IsNilpotent G) (d : ℕ) (_ : LogCoordinates.GroupChart (RealCoords d) G)
      (i : Γ →* G), Finite i.ker ∧ IsDiscrete (i.range : Set G)

theorem DiscreteRepresentationTheorem.completion (h : DiscreteRepresentationTheorem) :
    CompletionTheorem := by
  intro Γ _ _ _
  obtain ⟨G,_,_,_,_,d,J,i,hf,hd⟩ := h Γ
  obtain ⟨K,m,P,j,hk,hj,hc⟩ := J.discrete_completion i hd
  have ht : Finite j.ker := by rw [hk]; exact hf
  exact ⟨K,inferInstance,inferInstance,inferInstance,inferInstance,m,P,j,ht,hj,hc⟩

end OneSided
