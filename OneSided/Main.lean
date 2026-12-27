module

public import OneSided.Transitivity
public import OneSided.LeastPeriod
public import OneSided.Subexponential

/-!
# Transitivity from the moduli of periodic returns

In an application the cocycle represents the stable derivative of f in
isometric frames. The dimension in the geometry is the real dimension
of that cocycle. The time N is the positive iterate chosen to make the
one-step geometric estimates uniform.
-/

@[expose] public section

namespace OneSided

variable {M E : Type} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
  {f : M ≃ₜ M} (C : Cocycle (⇑f) E)

/-- Conditional form of the mixing conclusion of Theorem A. No rates of
different periodic points are compared. -/
theorem mixing_of_periodic_moduli (ergodicData : C.GapInputs) (geometry : GeometricInputs C)
    (periodic : C.leastPeriodModuli) : Mixing f :=
  mixing_of_iterated_data f geometry.positive geometry.spectral geometry.leaves
    (C.subexp_of_leastPeriodModuli ergodicData periodic)

/-- Conditional form of the transitivity conclusion, using Mathlib's
topologically transitive action of the nonnegative iterates of f. -/
theorem transitive_of_periodic_moduli (ergodicData : C.GapInputs) (geometry : GeometricInputs C)
    (periodic : C.leastPeriodModuli) : Transitive f :=
  (mixing_of_periodic_moduli C ergodicData geometry periodic).transitive

/-- The same conclusion stated directly on open sets, with no action notation. -/
theorem open_sets_hit (ergodicData : C.GapInputs) (geometry : GeometricInputs C)
    (periodic : C.leastPeriodModuli) (U V : Set M)
    (hu : IsOpen U) (u : U.Nonempty) (hv : IsOpen V) (v : V.Nonempty) :
    ∃ n : ℕ, ∃ x ∈ U, f^[n] x ∈ V :=
  transitive_iff.mp (transitive_of_periodic_moduli C ergodicData geometry periodic)
    U V hu u hv v

end OneSided
