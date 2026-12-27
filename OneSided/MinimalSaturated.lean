module

public import OneSided.Basin
public import Mathlib.Order.Zorn

/-!
# Minimal closed stable-saturated invariant sets

The intersection of a nonempty chain is nonempty by compactness. This
selection step uses neither a spectral decomposition nor hyperbolicity.
-/

@[expose] public section

namespace OneSided

open Set

variable {M : Type} [MetricSpace M]

/-- Nonempty closed invariant set containing every global stable leaf that it meets. -/
def SaturatedCore (g : M ≃ₜ M) (K : Set M) : Prop :=
  IsClosed K ∧ K.Nonempty ∧ (∀ x, g x ∈ K ↔ x ∈ K) ∧
    ∀ x ∈ K, ∀ y, Asymptotic g y x → y ∈ K

/-- Choose a minimal closed invariant union of stable leaves. -/
theorem minimal_saturated [CompactSpace M] [Nonempty M] (g : M ≃ₜ M) :
    ∃ K : Set M, SaturatedCore g K ∧ ∀ L : Set M, SaturatedCore g L → L ⊆ K → K ⊆ L := by
  have hall : SaturatedCore g univ :=
    ⟨isClosed_univ, univ_nonempty, fun _ => iff_of_true (mem_univ _) (mem_univ _),
      fun _ _ _ _ => mem_univ _⟩
  obtain ⟨K, _, hK⟩ := zorn_superset_nonempty {A | SaturatedCore g A} (by
    intro c hc hchain hne
    have hc' : ∀ A ∈ c, SaturatedCore g A := fun _ h => hc h
    have closed : ∀ A ∈ c, IsClosed A := fun A h => (hc' A h).1
    have : Nonempty c := hne.to_subtype
    have hdir : DirectedOn (· ⊇ ·) c := by
      intro A ha B hb
      rcases hchain.total ha hb with hab | hba
      · exact ⟨A, ha, Subset.rfl, hab⟩
      · exact ⟨B, hb, hba, Subset.rfl⟩
    have inhabited := IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
      (S := c) hdir (fun A h => (hc' A h).2.1)
      (fun A h => (closed A h).isCompact) closed
    refine ⟨⋂₀ c, ⟨isClosed_sInter closed, inhabited, ?_, ?_⟩, fun _ h => sInter_subset_of_mem h⟩
    · intro x
      simp only [mem_sInter]
      exact forall_congr' fun A => forall_congr' fun h => (hc' A h).2.2.1 x
    · intro x hx y hy
      exact mem_sInter.mpr fun A h => (hc' A h).2.2.2 x (mem_sInter.mp hx A h) y hy)
    univ hall
  exact ⟨K, hK.1, fun _ h => hK.2 h⟩

end OneSided
