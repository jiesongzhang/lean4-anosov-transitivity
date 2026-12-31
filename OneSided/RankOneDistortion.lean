module

public import OneSided.UnstableRestriction
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The one-dimensional case

No conformality assumption is needed for a line. Every invertible map has
condition number exactly one, in either direction and at every time.
-/

@[expose] public section
open Manifold Bundle Filter Topology Module
namespace OneSided

theorem FiberCocycle.condition_line {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X ≃L[ℝ] Y) (h : finrank ℝ X = 1) :
    condition T = 1 := by
  have : Nontrivial X := nontrivial_of_finrank_pos (by rw [h]; exact Nat.zero_lt_one : 0 < finrank ℝ X)
  apply le_antisymm
  · apply (condition_le_iff_stretch T zero_le_one).mpr
    intro u v
    by_cases hv : v = 0
    · simp [hv]
    obtain ⟨a,rfl⟩ := (finrank_eq_one_iff_of_ne_zero' v hv).mp h u
    rw [map_smul, norm_smul, norm_smul, one_mul, mul_right_comm]
  · have he : T.symm.toContinuousLinearMap.comp T.toContinuousLinearMap =
        ContinuousLinearMap.id ℝ X := by
      ext v
      exact T.symm_apply_apply v
    rw [condition, mul_comm, ← ContinuousLinearMap.norm_id (𝕜 := ℝ) (E := X), ← he]
    exact ContinuousLinearMap.opNorm_comp_le _ _

namespace AnosovSplitting
variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [Nonempty M] [ChartedSpace H M] [RiemannianBundle (fun x : M => TangentSpace I x)]
    {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (A : AnosovSplitting I f S U)
    (hf : MDifferentiable I I f) (hi : MDifferentiable I I f.symm)

include A

theorem Ks_line (h : ∀ x, finrank ℝ (S x) = 1) (n : ℕ) : stableSpace.Ks hf hi n = 1 := by
  have he (x : M) : FiberCocycle.condition (stableSpace.restriction hf hi n x) = 1 :=
    FiberCocycle.condition_line _ (by rw [← A.stable_eq x]; exact h x)
  simp [stableSpace.Ks, he]

theorem Ku_line (h : ∀ x, finrank ℝ (U x) = 1) (n : ℕ) : A.Ku hf hi n = 1 := by
  have he (x : M) : FiberCocycle.condition (A.unstableRestriction hf hi n x) = 1 :=
    FiberCocycle.condition_line _ (h x)
  simp [Ku, he]

theorem equation11_line (h : ∀ x, finrank ℝ (S x) = 1) : stableSpace.Equation11 hf hi := by
  simp [stableSpace.Equation11, A.Ks_line hf hi h]

theorem unstableEquation11_line (h : ∀ x, finrank ℝ (U x) = 1) :
    A.unstableEquation11 hf hi := by
  simp [unstableEquation11, A.Ku_line hf hi h]

end AnosovSplitting
end OneSided
