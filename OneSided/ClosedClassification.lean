module

public import OneSided.ContinuousDynamics
public import OneSided.LiftSpectrum
public import OneSided.SpectrumBridgeTorusGroup
public import OneSided.GromovGrowth

/-!
# Theorem A. One-sided subexponential distortion

The only dynamical hypotheses are the C² diffeomorphism, an invariant
uniformly hyperbolic splitting and the stable distortion assumption. The
rank hypothesis in the paper is retained at the named entry point. The
positive-rank result and the line case are also available separately.

The auxiliary metric, the local coordinates, Gromov's theorem and the
nilpotent completion are supplied by proofs in the import closure.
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

/-- Classification even when the stable rank is only known to be positive. -/
theorem classification_of_positive_rank (h : ∀ x, 0 < Module.finrank ℝ (S x)) :
    Mixing f ∧ ∃ (Δ : Type) (_ : Group Δ) (r : ℝ), 0 < r ∧ r < 1 ∧
      Nonempty (TorusClassification f (Module.finrank ℝ W) Δ r) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  have := A.nontrivial_of_stable x (h x)
  exact A.continuous_metric_classification hf hi rate growthTheorem

include dimS in
/-- Theorem A of *On Anosov diffeomorphisms with subexponential distortion*. -/
theorem theoremA :
    Mixing f ∧ ∃ (Δ : Type) (_ : Group Δ) (r : ℝ), 0 < r ∧ r < 1 ∧
      Nonempty (TorusClassification f (Module.finrank ℝ W) Δ r) :=
  A.classification_of_positive_rank hf hi rate (fun x ↦ lt_of_lt_of_le (by decide) (dimS x))

omit rate in
/-- A stable line has distortion one, with no rate assumption. -/
theorem classification_stable_line (h : ∀ x, Module.finrank ℝ (S x) = 1) :
    Mixing f ∧ ∃ (Δ : Type) (_ : Group Δ) (r : ℝ), 0 < r ∧ r < 1 ∧
      Nonempty (TorusClassification f (Module.finrank ℝ W) Δ r) :=
  A.classification_of_positive_rank hf hi
    (A.equation11_line (hf.mdifferentiable (by norm_num)) (hi.mdifferentiable (by norm_num)) h)
    (fun x ↦ by rw [h]; exact Nat.zero_lt_one)

include dimS in
/-- A direct application of Gromov to the uniform polynomial estimate. -/
theorem fundamental_virtually_nilpotent (x : M) :
    Group.IsVirtuallyNilpotent (FundamentalGroup M x) := by
  obtain ⟨_,_,⟨d,h⟩,_⟩ := A.stable_dynamics hf hi rate
    (fun y ↦ lt_of_lt_of_le (by decide) (dimS y))
  exact (h x).virtuallyNilpotent

include dimS in
/-- The stronger conclusion of the classification gives a normal finite-index
copy of ℤⁿ, with the rank equal to the manifold dimension. -/
theorem fundamental_lattice (x : M) :
    ∃ B : Subgroup (FundamentalGroup M x), B.Normal ∧ B.FiniteIndex ∧
      IsMulCommutative B ∧ Nonempty (B ≃* Multiplicative (Fin (Module.finrank ℝ W) → ℤ)) := by
  obtain ⟨_,Δ,_,r,_,_,⟨C⟩⟩ := A.theoremA hf hi dimS rate
  obtain ⟨B,hn,hf',hc,he,-⟩ := C.fundamental x
  exact ⟨B,hn,hf',hc,he⟩

omit rate in
/-- Applied to the expanding direction, with the **forward** derivative on U.
The final lines give the forward lift, the descended map and the forward conjugacy. -/
theorem theoremA_unstable (dimU : ∀ x, 2 ≤ Module.finrank ℝ (U x))
    (hu : A.unstableEquation11 (hf.mdifferentiable (by norm_num))
      (hi.mdifferentiable (by norm_num))) :
    Mixing f ∧ ∃ (Δ : Type) (_ : Group Δ) (r : ℝ)
      (C : TorusClassification f.symm (Module.finrank ℝ W) Δ r), 0 < r ∧ r < 1 ∧
    1 < r⁻¹ ∧
    (∀ v, IntegerPoint (C.lift.symm v) ↔ IntegerPoint v) ∧
    LiftHyperbolic C.lift.symm.toLinearEquiv.toLinearMap ∧
    (∀ z, RealEigenvalue C.lift.symm.toLinearEquiv.toLinearMap z → 1 < ‖z‖ → ‖z‖ = r⁻¹) ∧
    (∀ v, C.toral.symm (modOne v) = modOne (C.lift.symm v)) ∧
    (∀ t, C.model.symm (Orbit.mk C.action t) = Orbit.mk C.action (C.toral.symm t)) ∧
    (∀ x, C.conj (f x) = C.model.symm (C.conj x)) := by
  have hr := A.reverse (hf.mdifferentiable (by norm_num)) (hi.mdifferentiable (by norm_num))
  have hu' := (A.unstableEquation11_iff (hf.mdifferentiable (by norm_num))
    (hi.mdifferentiable (by norm_num)) (hf.of_le one_le_two) (hi.of_le one_le_two)).mp hu
  obtain ⟨hm,Δ,_,r,h0,h1,⟨C⟩⟩ := hr.theoremA hi hf dimU hu'
  exact ⟨Mixing.of_inverse hm,Δ,inferInstance,r,C,h0,h1,C.forward_of_inverse h0 h1⟩

end OneSided.AnosovSplitting
