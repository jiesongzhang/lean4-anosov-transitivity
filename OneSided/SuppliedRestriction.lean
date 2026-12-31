module

public import OneSided.UnstableRestriction

/-!
# Stable distortion on the supplied summand

The canonical contracting spaces and the subspaces appearing in the
Anosov hypothesis give the very same condition numbers. The final
criterion also works with any family specified by the derivative equation.
-/

@[expose] public section
open Manifold Bundle Function Set Filter Topology
namespace OneSided.AnosovSplitting

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [RiemannianBundle (fun x : M => TangentSpace I x)]
    {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (A : AnosovSplitting I f S U)
    (hf : MDifferentiable I I f) (hi : MDifferentiable I I f.symm)

include A

theorem stable_map_eq (n : ℕ) (x : M) :
    (S x).map (stableSpace.ambient hf hi n x).toLinearEquiv.toLinearMap = S (f^[n] x) := by
  rw [A.stable_eq, A.stable_eq, stableSpace.map_eq]

noncomputable def stableRestriction (n : ℕ) (x : M) :
    S x ≃L[ℝ] S (f^[n] x) :=
  (stableSpace.ambient hf hi n x).ofSubmodules _ _ (A.stable_map_eq hf hi n x)

theorem stableRestriction_apply (n : ℕ) (x : M) (u : S x) :
    (A.stableRestriction hf hi n x u).val = mfderiv I I (f^[n]) x u.val := rfl

theorem condition_eq_stableSpace (n : ℕ) (x : M) :
    FiberCocycle.condition (A.stableRestriction hf hi n x) =
      FiberCocycle.condition (stableSpace.restriction hf hi n x) := by
  have he : S = stableSpace I f := funext A.stable_eq
  subst S
  rfl

noncomputable def Ks (n : ℕ) : ℝ :=
  ⨆ x, FiberCocycle.condition (A.stableRestriction hf hi n x)

theorem Ks_eq_stableSpace (n : ℕ) : A.Ks hf hi n = stableSpace.Ks hf hi n := by
  simp only [Ks, stableSpace.Ks, A.condition_eq_stableSpace hf hi]

theorem stableEquation11_iff :
    Tendsto (fun n : ℕ => Real.log (A.Ks hf hi n) / (n : ℝ)) atTop (𝓝 0) ↔
      stableSpace.Equation11 hf hi := by
  simp only [stableSpace.Equation11, A.Ks_eq_stableSpace hf hi]

theorem derivative_formula_iff
    (L : ∀ (n : ℕ) (x : M), S x ≃L[ℝ] S (f^[n] x))
    (hL : ∀ n x (v : S x), (L n x v).val = mfderiv I I (f^[n]) x v.val) :
    Tendsto (fun n : ℕ => Real.log (⨆ x, ‖(L n x).toContinuousLinearMap‖ *
      ‖(L n x).symm.toContinuousLinearMap‖) / (n : ℝ)) atTop (𝓝 0) ↔
    stableSpace.Equation11 hf hi := by
  have he : L = A.stableRestriction hf hi := by
    funext n x
    apply ContinuousLinearEquiv.ext
    funext v
    exact Subtype.ext (hL n x v)
  rw [he]
  exact A.stableEquation11_iff hf hi

end OneSided.AnosovSplitting
