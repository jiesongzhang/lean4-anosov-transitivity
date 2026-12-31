module

public import OneSided.BundleHolderAlphaAuxiliary
public import OneSided.BundleHolderAlphaClassification
public import OneSided.BundleMetricDistance
public import OneSided.ProductCoverCriterion
public import OneSided.StatementA

/-!
# Dynamics and classification for a continuous tangent metric

The Hölder derivative hypothesis is independent of the metric. We
pass to a smooth auxiliary Riemannian bundle, keeping the same topology
and smooth atlas. The mixing, period, fundamental group and prescribed
action conclusions precede the use of the polynomial growth theorem.
-/

@[expose] public section
open Manifold Bundle
open scoped ContDiff
namespace OneSided.BundleMetric

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [ConnectedSpace M] [Nontrivial M]
    {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (hf : COneHolder I f) (hi : MDifferentiable I I f.symm)
    {R : Metric I M} (hc : ContinuousMetric R) (hs : SmoothMetric I R)
    (A : splitting R f S U)
    (hr : rate R (hf.c1.mdifferentiable one_ne_zero) hi)

include hf hi hc hs A hr

set_option backward.isDefEq.respectTransparency false in
theorem model_dynamics_alpha :
    Mixing f ∧
    (∀ O : Set M, IsOpen O → O.Nonempty →
      ∃ N : ℕ, ∀ n ≥ N, ∃ p ∈ O, Function.minimalPeriod f p = n) ∧
    (∃ d : ℕ, ∀ x : M, PolynomialGrowth (FundamentalGroup M x) d) ∧
    ProductCover.BasedClassification f f ∧
    (GrowthTheorem → ∃ (Δ : Type) (_ : Group Δ) (r : ℝ), 0 < r ∧ r < 1 ∧
      Nonempty (TorusClassification f (Module.finrank ℝ W) Δ r)) := by
  let _ : Metric I M := R
  let _ : IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x) := hc
  let _ : IsContMDiffRiemannianBundle I ∞ W (fun x : M => TangentSpace I x) := hs
  change AnosovSplitting I f S U at A
  have h₁ := hf.c1
  have h₂ := (hf.inverse hi).c1
  have hu : StableRate I f :=
    (stableSpace.equation11_iff_stretch h₁ h₂
      (hf := hf.c1.mdifferentiable one_ne_zero) (hi := hi)).mp hr
  have hsplit := A.split
  have hstable := A.stable
  have hunstable := A.unstable
  have hbounds := A.bounds
  let m := (inferInstance : MetricSpace M)
  let _ : MetricSpace M := pathMetric hc
  let _ : IsRiemannianManifold I M := riemannian_pathMetric hc
  have A' : AnosovSplitting I f S U := ⟨hsplit,hstable,hunstable,hbounds⟩
  obtain ⟨T,E,V,_,_,_,_,_,_,_,_,C,log,h,hj,hl,ha,frames,smoothLog,hd⟩ :=
    A'.localCharts_alpha hf hi
  have hrate := (stableSpace.equation11_iff_stretch h₁ h₂
    (hf := hf.c1.mdifferentiable one_ne_zero) (hi := hi)).mpr hu
  obtain ⟨hm,hp,hg⟩ := C.analytic_conclusions h hj hl A' ha frames smoothLog hd h₁ h₂ hrate
  have hp' := A'.projectedLog_of_holder (A'.holderProjection_of_frames frames) smoothLog
  have Q := C.quantitativePower h hj hl A' ha hp' hd h₁ h₂ hrate
  have B := Q.based_classification Q (ProductCover.basis_of_model I) (ProductCover.basis_of_model I)
  exact ⟨hm,hp,hg,@ProductCover.BasedClassification.mk M M m m f f B.fixed_left
    B.fixed_right B.classification B.outer B.marked,
    fun growth => (A'.paper_classification_alpha hf hi hrate growth).2⟩

end OneSided.BundleMetric

namespace OneSided.AnosovSplitting

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [CompactSpace M] [ConnectedSpace M] [Nontrivial M]
    {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (A : AnosovSplitting I f S U)
    (hf : COneHolder I f) (hi : MDifferentiable I I f.symm)
    (rate : stableSpace.Equation11 (hf.c1.mdifferentiable one_ne_zero)
      hi)

include A hf hi rate

theorem continuous_dynamics_alpha :
    Mixing f ∧
    (∀ O : Set M, IsOpen O → O.Nonempty →
      ∃ N : ℕ, ∀ n ≥ N, ∃ p ∈ O, Function.minimalPeriod f p = n) ∧
    (∃ d : ℕ, ∀ x : M, PolynomialGrowth (FundamentalGroup M x) d) ∧
    ProductCover.BasedClassification f f ∧
    (GrowthTheorem → ∃ (Δ : Type) (_ : Group Δ) (r : ℝ), 0 < r ∧ r < 1 ∧
      Nonempty (TorusClassification f (Module.finrank ℝ W) Δ r)) := by
  obtain ⟨R',hc,hs,A',hr⟩ := A.smooth_replacement_c1 hf.c1 (hf.inverse hi).c1 rate
  exact BundleMetric.model_dynamics_alpha hf hi hc hs A' hr

theorem continuous_classification_alpha (growth : GrowthTheorem) :
    Mixing f ∧ ∃ (Δ : Type) (_ : Group Δ) (r : ℝ), 0 < r ∧ r < 1 ∧
      Nonempty (TorusClassification f (Module.finrank ℝ W) Δ r) := by
  obtain ⟨hm,_,_,_,ht⟩ := A.continuous_dynamics_alpha hf hi rate
  exact ⟨hm,ht growth⟩

omit [Nontrivial M] in
theorem theoremA_alpha_of_growth (dimS : ∀ x, 2 ≤ Module.finrank ℝ (S x))
    (growth : GrowthTheorem) :
    Mixing f ∧ ∃ (Δ : Type) (_ : Group Δ) (r : ℝ), 0 < r ∧ r < 1 ∧
      Nonempty (TorusClassification f (Module.finrank ℝ W) Δ r) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  have := A.nontrivial_of_stable x (lt_of_lt_of_le (by decide) (dimS x))
  exact A.continuous_classification_alpha hf hi rate growth

end OneSided.AnosovSplitting
