module

public import OneSided.FrameRegularity

/-!
# Centered parametrizations before choosing uniform neighborhoods

The centers cover the manifold. The family is jointly continuous at
its zero section. The smoothness and derivative conditions concern
only the spatial variables and do not require a smooth parameter space.
-/

@[expose] public section

open Manifold Function Filter Topology

namespace OneSided

structure CenteredFamily (M T E V : Type) [MetricSpace M] [MetricSpace T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] where
  π : T → M
  proj : Continuous π
  onto : Surjective π
  φ : T → E × V → M
  center : ∀ t, φ t 0 = π t
  cont : ∀ t, ContinuousAt (fun y : T × E × V => φ y.1 y.2) (t,0)

namespace CenteredFamily

variable {W H M T E V : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] [MetricSpace M] [ChartedSpace H M] [MetricSpace T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (C : CenteredFamily M T E V) (I : ModelWithCorners ℝ W H)

/-- The neighborhood may depend on the frame. -/
def Smooth : Prop :=
  ∀ p : T, ∀ᶠ y : T × E × V in 𝓝 (p,0),
    IsLocalDiffeomorphAt 𝓘(ℝ,E × V) I 1 (C.φ y.1) y.2

/-- The reference chart is fixed separately for each limit. -/
def JointParam : Prop :=
  ∀ p : T, ContinuousAt (fun y : T × E × V =>
    fderiv ℝ (extChartAt I (C.π p) ∘ C.φ y.1) y.2) (p,0)

end CenteredFamily
end OneSided
