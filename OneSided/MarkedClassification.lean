module

public import OneSided.ManuscriptGeometry
public import OneSided.ContinuousDynamics

/-!
# A marked classification of pairs of Anosov systems

On two possibly different manifolds, conjugacy is equivalent to equality
of the induced dynamics on fundamental groups, up to the choice of fixed
points and marking. This follows before Gromov's theorem is used.
-/

@[expose] public section
open Manifold Bundle
open scoped ContDiff
namespace OneSided.BundleMetric

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [ConnectedSpace M]
    {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (hf : ContMDiff I I 2 f) (hi : ContMDiff I I 2 f.symm)
    {R : Metric I M} (hc : ContinuousMetric R) (hs : SmoothMetric I R)
    (A : splitting R f S U)
    (hr : rate R (hf.mdifferentiable (by norm_num)) (hi.mdifferentiable (by norm_num)))

include hf hi hc hs A hr

set_option backward.isDefEq.respectTransparency false in
theorem path_quantity :
    let _ : MetricSpace M := pathMetric hc
    ProductCover.HasQuantitativePower f := by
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
  let _ : MetricSpace M := pathMetric hc
  let _ : IsRiemannianManifold I M := riemannian_pathMetric hc
  have A' : AnosovSplitting I f S U := ⟨hsplit,hstable,hunstable,hbounds⟩
  have hrate := (stableSpace.equation11_iff_stretch h₁ h₂
    (hf := hf.mdifferentiable (by norm_num)) (hi := hi.mdifferentiable (by norm_num))).mpr hu
  exact A'.quantitative_geometry hf hi hrate

end OneSided.BundleMetric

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
    (rate : stableSpace.Equation11 (hf.mdifferentiable (by norm_num))
      (hi.mdifferentiable (by norm_num)))

include A hf hi rate

theorem compatible_quantity :
    ∃ (R : BundleMetric.Metric I M) (hc : BundleMetric.ContinuousMetric R),
      let _ : MetricSpace M := BundleMetric.pathMetric hc
      ProductCover.HasQuantitativePower f := by
  obtain ⟨R,hc,hs,A',hr⟩ := A.smooth_replacement hf hi rate
  exact ⟨R,hc,BundleMetric.path_quantity hf hi hc hs A' hr⟩

variable {W' H' N : Type} [NormedAddCommGroup W'] [NormedSpace ℝ W']
    [FiniteDimensional ℝ W'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ W' H'}
    [I'.Boundaryless] [MetricSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
    [RiemannianBundle (fun x : N => TangentSpace I' x)]
    [IsContinuousRiemannianBundle W' (fun x : N => TangentSpace I' x)]
    [CompactSpace N] [ConnectedSpace N]
    {g : N ≃ₜ N} {S' U' : ∀ x : N, Submodule ℝ (TangentSpace I' x)}
    (B : AnosovSplitting I' g S' U')
    (hg : ContMDiff I' I' 2 g) (hj : ContMDiff I' I' 2 g.symm)
    (rate' : stableSpace.Equation11 (hg.mdifferentiable (by norm_num))
      (hj.mdifferentiable (by norm_num)))

include B hg hj rate'

set_option backward.isDefEq.respectTransparency false in
theorem conjugacy_classification : ProductCover.BasedClassification f g := by
  let m := (inferInstance : MetricSpace M)
  let n := (inferInstance : MetricSpace N)
  obtain ⟨R,hc,Q⟩ := A.compatible_quantity hf hi rate
  obtain ⟨R',hc',Q'⟩ := B.compatible_quantity hg hj rate'
  let _ : MetricSpace M := BundleMetric.pathMetric hc
  let _ : MetricSpace N := BundleMetric.pathMetric hc'
  have P := Q.based_classification Q' (ProductCover.basis_of_model I) (ProductCover.basis_of_model I')
  exact @ProductCover.BasedClassification.mk M N m n f g P.fixed_left P.fixed_right
    P.classification P.outer P.marked

end OneSided.AnosovSplitting
