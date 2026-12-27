module

public import OneSided.LeafCore
public import OneSided.Spectral

/-!
# The spectral route to mixing and transitivity

For transitivity alone, OneSided.Direct constructs a transitive source
from the brackets in the same leaf data without using this module.
-/

@[expose] public section

namespace OneSided

variable {M : Type} [MetricSpace M] {d : ℕ} {D : ℕ → ℝ}
  {f g : M ≃ₜ M} [CompactSpace M] [PreconnectedSpace M]

theorem transitive_of_subexp (s : Spectral g) (geometry : LeafGeometry g d D)
    (hs : Subexp D) : Transitive g := by
  rcases s.alternative with h | ⟨⟨P⟩⟩
  · exact h
  · exact ((no_repeller geometry hs).false P).elim

theorem mixing_of_subexp (s : Spectral g) (geometry : LeafGeometry g d D)
    (hs : Subexp D) : Mixing g :=
  s.mixing (no_repeller geometry hs)

/-- Apply the assertion only to the selected iterate, then recover the
open-set hitting property for f. -/
theorem transitive_of_iterated_data (f : M ≃ₜ M) (N : ℕ) (s : Spectral (power f N))
    (geometry : LeafGeometry (power f N) d (fun j => D (N * j))) (hs : Subexp D) :
    Transitive f :=
  of_iterate (N := N) (transitive_of_subexp s geometry (hs.iterate N))

theorem mixing_of_iterated_data (f : M ≃ₜ M) {N : ℕ} (hN : 0 < N)
    (s : Spectral (power f N))
    (geometry : LeafGeometry (power f N) d (fun j => D (N * j))) (hs : Subexp D) :
    Mixing f :=
  mixing_of_iterate hN (mixing_of_subexp s geometry (hs.iterate N))

end OneSided
