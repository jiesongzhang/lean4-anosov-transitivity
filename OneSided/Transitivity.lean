module

public import OneSided.GeometricCore
public import OneSided.Cocycle

/-!
# Transitivity from periodic rates
-/

@[expose] public section

namespace OneSided

open Function

variable {M : Type} [MetricSpace M] [CompactSpace M] [PreconnectedSpace M] {d : ℕ}
  {f : M ≃ₜ M}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
  [Nonempty M] (C : Cocycle (⇑f) E)

/-- Periodic-rate version with the identification of the return exponents
stated in the spectrum input. Rates of different orbits may be unrelated. -/
theorem transitive_of_one_rate (rates : C.Spectrum)
    (hp : ∀ x : M, ∀ k : ℕ, 0 < k → IsPeriodicPt (⇑f) k x → rates.lo x k = rates.hi x k)
    (N : ℕ) (s : Spectral (power f N))
    (geometry : LeafGeometry (power f N) d (fun j => C.envelope (N * j))) :
    Transitive f :=
  transitive_of_iterated_data f N s geometry (rates.criterion.mp hp)

theorem mixing_of_one_rate (rates : C.Spectrum)
    (hp : ∀ x : M, ∀ k : ℕ, 0 < k → IsPeriodicPt (⇑f) k x → rates.lo x k = rates.hi x k)
    {N : ℕ} (hN : 0 < N) (s : Spectral (power f N))
    (geometry : LeafGeometry (power f N) d (fun j => C.envelope (N * j))) :
    Mixing f :=
  mixing_of_iterated_data f hN s geometry (rates.criterion.mp hp)

end OneSided
