module

public import OneSided.BundleHolderLine
public import OneSided.HolderClassification

/-!
# Codimension one and dimension at most three

These corollaries remove the growth parameter of the geometric argument.
One fibre of rank one suffices, with either choice of time direction.
There are no hypotheses on distortion or on the fundamental group.
-/

@[expose] public section
open Manifold Bundle Function Module Matrix Filter Topology
open scoped ContDiff
namespace OneSided.AnosovSplitting

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [ConnectedSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (A : AnosovSplitting I f S U)
    (hf : COneHolder I f) (hi : MDifferentiable I I f.symm)

local notation "d" => finrank ℝ W

include A hf hi

theorem stable_line_torus (x : M) (hx : finrank ℝ (S x) = 1) :
    Mixing f ∧ ∃ (H : M ≃ₜ StandardTorus d) (T : StandardTorus d ≃ₜ StandardTorus d)
      (B : (Matrix (Fin d) (Fin d) ℤ)ˣ) (r : ℝ), 0 < r ∧ r < 1 ∧
      (∀ y, H (f y) = T (H y)) ∧
      (∀ v, T (modOne v) = modOne (B.val.map (Int.castRingHom ℝ) *ᵥ v)) ∧
      (∀ z : ℂ, (B.val.charpoly.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ = r ∨ 1 < ‖z‖) :=
  A.torus_of_stable_line hf hi x hx growthTheorem

theorem unstable_line_torus (x : M) (hx : finrank ℝ (U x) = 1) :
    Mixing f ∧ ∃ (H : M ≃ₜ StandardTorus d) (T : StandardTorus d ≃ₜ StandardTorus d)
      (B : (Matrix (Fin d) (Fin d) ℤ)ˣ) (r : ℝ), 1 < r ∧
      (∀ y, H (f y) = T (H y)) ∧
      (∀ v, T (modOne v) = modOne (B.val.map (Int.castRingHom ℝ) *ᵥ v)) ∧
      (∀ z : ℂ, (B.val.charpoly.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ = r ∨ ‖z‖ < 1) :=
  A.torus_of_unstable_line hf hi x hx growthTheorem

theorem franks_newhouse (x : M)
    (hx : finrank ℝ (S x) = 1 ∨ finrank ℝ (U x) = 1) :
    Mixing f ∧ ∃ (H : M ≃ₜ StandardTorus d) (T : StandardTorus d ≃ₜ StandardTorus d)
      (B : (Matrix (Fin d) (Fin d) ℤ)ˣ),
      (∀ y, H (f y) = T (H y)) ∧
      (∀ v, T (modOne v) = modOne (B.val.map (Int.castRingHom ℝ) *ᵥ v)) ∧
      (∀ z : ℂ, (B.val.charpoly.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ ≠ 1) :=
  A.torus_of_codimension_one hf hi x hx growthTheorem

theorem dimension_le_three [Nontrivial M] (hd : d ≤ 3) :
    Mixing f ∧ ∃ (H : M ≃ₜ StandardTorus d) (T : StandardTorus d ≃ₜ StandardTorus d)
      (B : (Matrix (Fin d) (Fin d) ℤ)ˣ),
      (∀ y, H (f y) = T (H y)) ∧
      (∀ v, T (modOne v) = modOne (B.val.map (Int.castRingHom ℝ) *ᵥ v)) ∧
      (∀ z : ℂ, (B.val.charpoly.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ ≠ 1) :=
  A.torus_of_dimension_le_three hf hi hd growthTheorem

end OneSided.AnosovSplitting
