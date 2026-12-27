module

public import OneSided.Bracket
public import Mathlib.Topology.UnitInterval

/-!
# Short arcs in forward orbit cores
-/

@[expose] public section

open Set Metric unitInterval

namespace OneSided

variable {M : Type} [MetricSpace M]

/-- Nearby points in a forward orbit core can be joined inside that core by
an arc with speed controlled by the ambient distance of its endpoints. -/
def CoreArcs (g : M ≃ₜ M) (γ δ C : ℝ) : Prop :=
  ∀ x y : M, y ∈ orbitCore g γ x → dist x y < δ →
    ∃ c : I → M, c 0 = x ∧ c 1 = y ∧ (∀ t, c t ∈ orbitCore g γ x) ∧
      ∀ s t, dist (c s) (c t) ≤ C * dist x y * dist s t

end OneSided
