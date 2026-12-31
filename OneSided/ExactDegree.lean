module

public import OneSided.ClosedClassification
public import OneSided.SharpWordGrowth

/-!
# The optimal polynomial exponent is the manifold dimension

Gromov's theorem only uses an unspecified coarse exponent.
Once we have a torus covering, the least possible exponent for the
fundamental group is determined by the rank of the lattice.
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
    [CompactSpace M] [ConnectedSpace M]
    {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (A : AnosovSplitting I f S U)
    (hf : ContMDiff I I 2 f) (hi : ContMDiff I I 2 f.symm)
    (dimS : ∀ x, 2 ≤ Module.finrank ℝ (S x))
    (rate : stableSpace.Equation11 (hf.mdifferentiable (by norm_num))
      (hi.mdifferentiable (by norm_num)))

include A hf hi rate

include dimS in
theorem fundamental_growth_degree (x : M) (k : ℕ) :
    PolynomialGrowth (FundamentalGroup M x) k ↔ Module.finrank ℝ W ≤ k := by
  obtain ⟨_,_,⟨_,h⟩,_⟩ := A.stable_dynamics hf hi rate
    (fun y ↦ lt_of_lt_of_le (by decide) (dimS y))
  have : Group.FG (FundamentalGroup M x) := (h x).1
  obtain ⟨N,hn,hfin,_,⟨e⟩⟩ := A.fundamental_lattice hf hi dimS rate x
  exact LatticeGrowth.polynomial_iff e k

include dimS in
theorem fundamental_growth_bounds (x : M) {S₀ : Set (FundamentalGroup M x)}
    (hgen : Subgroup.closure S₀ = ⊤) (hs : S₀.Finite) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, (wordBall S₀ n).Finite ∧
      c * (1 + (n : ℝ))^(Module.finrank ℝ W) ≤ ((wordBall S₀ n).ncard : ℝ) ∧
      ((wordBall S₀ n).ncard : ℝ) ≤ C * (1 + (n : ℝ))^(Module.finrank ℝ W) := by
  obtain ⟨N,hn,hfin,_,⟨e⟩⟩ := A.fundamental_lattice hf hi dimS rate x
  exact LatticeGrowth.sharp e hgen hs

end OneSided.AnosovSplitting
