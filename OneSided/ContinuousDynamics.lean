module

public import OneSided.ClosedAnosov
public import OneSided.BundleMetric
public import OneSided.RankOneDistortion

/-!
# The dynamical part for a continuous Riemannian metric

These conclusions precede the use of the polynomial growth theorem. The
metric change preserves the topology and the derivatives in local coordinates.
In particular the asserted periods are least periods of the given map.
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
    (hf : ContMDiff I I 2 f) (hi : ContMDiff I I 2 f.symm)
    {R : Metric I M} (hc : ContinuousMetric R) (hs : SmoothMetric I R)
    (A : splitting R f S U)
    (hr : rate R (hf.mdifferentiable (by norm_num)) (hi.mdifferentiable (by norm_num)))

include hf hi hc hs A hr

set_option backward.isDefEq.respectTransparency false in
theorem model_dynamics :
    Mixing f ∧
    (∀ O : Set M, IsOpen O → O.Nonempty →
      ∃ N : ℕ, ∀ n ≥ N, ∃ p ∈ O, Function.minimalPeriod f p = n) ∧
    (∃ d : ℕ, ∀ x : M, PolynomialGrowth (FundamentalGroup M x) d) ∧
    ProductCover.BasedClassification f f := by
  let _ : Metric I M := R
  let _ : IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x) := hc
  let _ : IsContMDiffRiemannianBundle I ∞ W (fun x : M => TangentSpace I x) := hs
  change AnosovSplitting I f S U at A
  have h₁ := hf.of_le one_le_two
  have h₂ := hi.of_le one_le_two
  have hu : StableRate I f :=
    (stableSpace.equation11_iff_stretch h₁ h₂
      (hf := hf.mdifferentiable (by norm_num)) (hi := hi.mdifferentiable (by norm_num))).mp hr
  have hsplit := A.split
  have hstable := A.stable
  have hunstable := A.unstable
  have hbounds := A.bounds
  let m := (inferInstance : MetricSpace M)
  let _ : MetricSpace M := pathMetric hc
  let _ : IsRiemannianManifold I M := riemannian_pathMetric hc
  have A' : AnosovSplitting I f S U := ⟨hsplit,hstable,hunstable,hbounds⟩
  obtain ⟨T,E,V,_,_,_,_,_,_,_,_,C,log,h,hj,hl,ha,frames,smoothLog,hd⟩ :=
    A'.localCharts hf hi
  have hrate := (stableSpace.equation11_iff_stretch h₁ h₂
    (hf := hf.mdifferentiable (by norm_num)) (hi := hi.mdifferentiable (by norm_num))).mpr hu
  obtain ⟨hm,hp,hg⟩ := C.analytic_conclusions h hj hl A' ha frames smoothLog hd h₁ h₂ hrate
  have hp' := A'.projectedLog_of_holder (A'.holderProjection_of_frames frames) smoothLog
  have Q := C.quantitativePower h hj hl A' ha hp' hd h₁ h₂ hrate
  have B := Q.based_classification Q (ProductCover.basis_of_model I) (ProductCover.basis_of_model I)
  exact ⟨hm,hp,hg,@ProductCover.BasedClassification.mk M M m m f f B.fixed_left
    B.fixed_right B.classification B.outer B.marked⟩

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
    (hf : ContMDiff I I 2 f) (hi : ContMDiff I I 2 f.symm)
    (rate : stableSpace.Equation11 (hf.mdifferentiable (by norm_num))
      (hi.mdifferentiable (by norm_num)))

include A hf hi rate

theorem continuous_dynamics :
    Mixing f ∧
    (∀ O : Set M, IsOpen O → O.Nonempty →
      ∃ N : ℕ, ∀ n ≥ N, ∃ p ∈ O, Function.minimalPeriod f p = n) ∧
    (∃ d : ℕ, ∀ x : M, PolynomialGrowth (FundamentalGroup M x) d) ∧
    ProductCover.BasedClassification f f := by
  obtain ⟨R',hc,hs,A',hr⟩ := A.smooth_replacement hf hi rate
  exact BundleMetric.model_dynamics hf hi hc hs A' hr

omit [Nontrivial M] in
theorem stable_dynamics (dimS : ∀ x, 0 < Module.finrank ℝ (S x)) :
    Mixing f ∧
    (∀ O : Set M, IsOpen O → O.Nonempty →
      ∃ N : ℕ, ∀ n ≥ N, ∃ p ∈ O, Function.minimalPeriod f p = n) ∧
    (∃ d : ℕ, ∀ x : M, PolynomialGrowth (FundamentalGroup M x) d) ∧
    ProductCover.BasedClassification f f := by
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  have := A.nontrivial_of_stable x (dimS x)
  exact A.continuous_dynamics hf hi rate

end OneSided.AnosovSplitting
