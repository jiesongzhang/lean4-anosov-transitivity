module

public import PaperLib.Dynamics.Topological.Expansivity
public import Mathlib.Topology.MetricSpace.IsometricSMul
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.Topology.Covering.Deck

/-!
# Dynamics and group actions on unbounded covers

All bounds are in the metric upstairs. A bounded error may be arbitrarily
large. The target property is deliberately distinct from local shadowing.
-/

@[expose] public section
namespace OneSided

structure OrbitNet (Γ X : Type*) [Group Γ] [MetricSpace X] [MulAction Γ X] where
  o : X
  finite : ∀ R : ℝ, {g : Γ | dist (g • o) o ≤ R}.Finite
  dense : ∃ R : ℝ, ∀ x : X, ∃ g : Γ, dist x (g • o) ≤ R

variable {X : Type*} [MetricSpace X]

def BoundedProduct (F : X ≃ₜ X) : Prop :=
  ∀ y z : X, ∃! v : X, (∃ C : ℝ, ∀ n : ℕ, dist (F^[n] v) (F^[n] y) ≤ C) ∧
    (∃ C : ℝ, ∀ n : ℕ, dist (F.symm^[n] v) (F.symm^[n] z) ≤ C)

def BoundedExpansive (F : X ≃ₜ X) : Prop :=
  ∀ y z : X, (∃ C : ℝ, ∀ n : ℤ, dist ((F^n) y) ((F^n) z) ≤ C) → y = z

def GlobalShadow (F : X ≃ₜ X) : Prop :=
  ∀ R : ℝ, ∃ C : ℝ, ∀ u : ℤ → X, (∀ n, dist (F (u n)) (u (n+1)) ≤ R) →
    ∃ z, ∀ n : ℤ, dist ((F^n) z) (u n) ≤ C

end OneSided
