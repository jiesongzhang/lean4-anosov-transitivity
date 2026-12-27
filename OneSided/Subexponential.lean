module

public import OneSided.GeometricCore
public import OneSided.Equation11

/-!
# Topological mixing under equation (1.1) and cyclic source data
-/

@[expose] public section

open Filter Set Real

namespace OneSided
variable {M E : Type} [MetricSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [CompactSpace M] [ConnectedSpace M]
  {f : M ≃ₜ M} (C : Cocycle (⇑f) E)

/-- Geometric inputs for a fixed positive iterate. The hypotheses describe
local plaques, volume comparison data, and the geometry of short holonomies.
They have to be instantiated separately for the smooth problem. -/
structure GeometricInputs where
  dimension : 2 ≤ Module.finrank ℝ E
  N : ℕ
  positive : 0 < N
  spectral : Spectral (power f N)
  leaves : LeafGeometry (power f N) (Module.finrank ℝ E) (fun j => C.envelope (N * j))

/-- Topological mixing of the original map under equation (1.1). -/
theorem mixing_of_eq11 (geometry : GeometricInputs C) (h : C.Equation11) : Mixing f :=
  mixing_of_iterate geometry.positive
    (geometry.spectral.mixing (no_repeller_of_eq11 C geometry.leaves h))

theorem transitive_of_eq11 (geometry : GeometricInputs C) (h : C.Equation11) : Transitive f :=
  (mixing_of_eq11 C geometry h).transitive

/-- Every sufficiently large iterate hits the target open set. -/
theorem open_sets_of_eq11 (geometry : GeometricInputs C) (h : C.Equation11) (U V : Set M)
    (hu : IsOpen U) (u : U.Nonempty) (hv : IsOpen V) (v : V.Nonempty) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ x ∈ U, f^[n] x ∈ V :=
  eventually_atTop.mp (mixing_of_eq11 C geometry h U V hu u hv v)

/-- The unstable version uses the direct result for the inverse map. -/
theorem mixing_of_inverse_eq11 (D : Cocycle (⇑f.symm) E) (geometry : GeometricInputs D)
    (h : D.Equation11) : Mixing f := by
  intro U V hu u hv v
  filter_upwards [mixing_of_eq11 D geometry h V U hv v hu u] with n hn
  obtain ⟨x,hx,hy⟩ := hn
  refine ⟨_,hy,?_⟩
  rwa [(show Function.LeftInverse (⇑f) (⇑f.symm) from f.right_inv).iterate n]

end OneSided
