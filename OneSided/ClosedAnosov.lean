module

public import OneSided.BundleHolder
public import OneSided.StatementA
public import OneSided.DirectionRate
public import OneSided.InverseTorus

/-!
# Mixing and growth on closed manifolds

The statements here use neither Gromov's theorem nor any atlas supplied by
the caller. They can be built separately from the classification dependency.
-/

@[expose] public section
open Manifold Bundle
open scoped ContDiff
namespace OneSided.AnosovSplitting

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] [CompactSpace M] [ConnectedSpace M]
    [IsContMDiffRiemannianBundle I 1 W (fun x : M => TangentSpace I x)]
    {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (A : AnosovSplitting I f S U)
    (hf : ContMDiff I I 2 f) (hi : ContMDiff I I 2 f.symm)

    (dimS : ∀ x : M, 2 ≤ Module.finrank ℝ (S x))
    (rate : stableSpace.Equation11 (hf.mdifferentiable (by norm_num))
      (hi.mdifferentiable (by norm_num)))

include A hf hi dimS rate

/-- The results preceding Gromov's theorem. The last equivalence tests
virtual abelianness of the fundamental group at just one base point. -/
theorem closed_reduction (x : M) :
    Mixing f ∧ (∃ d : ℕ, ∀ y, PolynomialGrowth (FundamentalGroup M y) d) ∧
    ProductCover.BasedClassification f f ∧
    ((∃ (Δ : Type) (_ : Group Δ) (r : ℝ), 0 < r ∧ r < 1 ∧
        Nonempty (TorusClassification f (Module.finrank ℝ W) Δ r)) ↔
      ∃ B : Subgroup (FundamentalGroup M x), B.FiniteIndex ∧ IsMulCommutative B) :=
  A.reduction hf hi dimS rate (A.localCharts hf hi) x

/-- Both uniform polynomial growth and the open-set mixing assertion. -/
theorem closed_mixing_growth :
    Mixing f ∧ ∃ d : ℕ, ∀ x, PolynomialGrowth (FundamentalGroup M x) d := by
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  obtain ⟨hm, hg, _⟩ := A.closed_reduction hf hi dimS rate x
  exact ⟨hm, hg⟩

omit dimS rate in
/-- Expanding bundle hypothesis expressed entirely with forward iterates. -/
theorem closed_unstable_mixing_growth (dimU : ∀ x, 2 ≤ Module.finrank ℝ (U x))
    (hu : DirectionRate I f U) :
    Mixing f ∧ ∃ d : ℕ, ∀ x, PolynomialGrowth (FundamentalGroup M x) d := by
  have hr := A.reverse (hf.mdifferentiable (by norm_num)) (hi.mdifferentiable (by norm_num))
  have hu' := (A.forward_unstable_iff (hf.of_le (by norm_num)) (hi.of_le (by norm_num))).mp hu
  obtain ⟨hm, hg⟩ := hr.closed_mixing_growth hi hf dimU hu'
  exact ⟨Mixing.of_inverse hm, hg⟩

end OneSided.AnosovSplitting
