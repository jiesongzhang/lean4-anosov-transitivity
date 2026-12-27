module

public import OneSided.FiberProducts
public import OneSided.Source
public import OneSided.Pointwise

/-!
# Transitivity from zero distortion rate without spectral decomposition

The only dynamical input besides the growth bound is leaf geometry for
one iterate. Its bracket supplies a transitive source. The geometric
argument excludes a proper source. This proof makes no use of mixing.
-/

@[expose] public section

open Function Set Filter

namespace OneSided

variable {M : Type} [MetricSpace M] [CompactSpace M] [ConnectedSpace M]
  {f : M ≃ₜ M} {N d : ℕ}

/-- Intrinsic statement for products between different fibers. -/
theorem transitive_of_intrinsic_zero_rate {V : M → Type} [∀ x, NormedAddCommGroup (V x)]
    [∀ x, NormedSpace ℝ (V x)] (C : FiberCocycle (⇑f) V)
    (leaves : LeafGeometry (power f N) d (fun j => C.envelope (N*j)))
    (h : C.Equation11) : Transitive f := by
  apply of_iterate (N := N)
  exact leaves.W.brackets.transitive_or_repeller.resolve_right
    (fun ⟨P⟩ => (no_repeller leaves ((C.subexp_of_eq11 h).iterate N)).false P)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (C : Cocycle (⇑f) E)

/-- Equation (1.1) implies transitivity under leaf geometry alone.
The exponent is computed from a supremum at each fixed length. -/
theorem transitive_of_zero_rate
    (leaves : LeafGeometry (power f N) (Module.finrank ℝ E) (fun j => C.envelope (N*j)))
    (h : C.Equation11) : Transitive f := by
  apply of_iterate (N := N)
  exact leaves.W.brackets.transitive_or_repeller.resolve_right
    (fun ⟨P⟩ => (no_repeller_of_eq11 C leaves h).false P)

/-- Open-set form. No requirement on the other bundle or on periodic data. -/
theorem hit_of_zero_rate
    (leaves : LeafGeometry (power f N) (Module.finrank ℝ E) (fun j => C.envelope (N*j)))
    (h : C.Equation11) (U V : Set M)
    (hu : IsOpen U) (u : U.Nonempty) (hv : IsOpen V) (v : V.Nonempty) :
    ∃ n : ℕ, ∃ x ∈ U, f^[n] x ∈ V :=
  transitive_iff.mp (transitive_of_zero_rate C leaves h) U V hu u hv v

open scoped Topology

variable [Nontrivial E]

/-- The zero-rate hypothesis can also be tested separately at each base point. -/
theorem transitive_of_pointwise_zero
    (leaves : LeafGeometry (power f N) (Module.finrank ℝ E) (fun j => C.envelope (N*j)))
    (h : ∀ x, Tendsto (fun n : ℕ => C.logDist n x / (n : ℝ)) atTop (𝓝 0)) :
    Transitive f :=
  transitive_of_zero_rate C leaves (C.equation11_of_pointwise_zero h)

/-- Exact zero logarithmic distortion at each step. -/
theorem transitive_of_zero_step
    (leaves : LeafGeometry (power f N) (Module.finrank ℝ E) (fun j => C.envelope (N*j)))
    (h : ∀ x, Real.log (distortion (C.step x)) = 0) : Transitive f :=
  transitive_of_zero_rate C leaves (C.equation11_of_zero_step h)

end OneSided
