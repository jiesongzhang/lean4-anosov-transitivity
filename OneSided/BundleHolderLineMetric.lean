module

public import OneSided.BundleHolderLineRank
public import OneSided.BundleHolderAlpha

/-!
# The dimension comparison for a continuous tangent metric

The stable and unstable dimensions are determined by the topological
model, also for a tangent metric with no derivatives. A stable line
therefore forces all finite quotient transformations to be translations.
-/

@[expose] public section
open Manifold Bundle Function Module
open scoped ContDiff
namespace OneSided
open TorusLine

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [ConnectedSpace M]
    {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    {n : ℕ} {Δ : Type} [Group Δ] {r : ℝ}

namespace BundleMetric

set_option backward.isDefEq.respectTransparency false in
theorem ranks_for_metric (hf : COneHolder I f) (hi : MDifferentiable I I f.symm)
    {R : Metric I M} (hc : ContinuousMetric R) (hs : SmoothMetric I R)
    (A : splitting R f S U) (C : TorusClassification f n Δ r) (x : M) :
    finrank ℝ (bounded C.lift) = finrank ℝ (S x) ∧
      finrank ℝ (bounded C.lift.symm) = finrank ℝ (U x) := by
  let _ : Metric I M := R
  let _ : IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x) := hc
  let _ : IsContMDiffRiemannianBundle I ∞ W (fun x : M => TangentSpace I x) := hs
  change AnosovSplitting I f S U at A
  have hsplit := A.split
  have hstable := A.stable
  have hunstable := A.unstable
  have hbounds := A.bounds
  let _ : MetricSpace M := pathMetric hc
  let _ : IsRiemannianManifold I M := riemannian_pathMetric hc
  have A' : AnosovSplitting I f S U := ⟨hsplit,hstable,hunstable,hbounds⟩
  exact A'.model_ranks_smooth hf hi C x

end BundleMetric

namespace AnosovSplitting
open BundleMetric

variable [R : RiemannianBundle (fun x : M => TangentSpace I x)]
    [hR : IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    (A : AnosovSplitting I f S U) (hf : COneHolder I f) (hi : MDifferentiable I I f.symm)

include A hf hi

theorem model_ranks (C : TorusClassification f n Δ r) (x : M) :
    finrank ℝ (bounded C.lift) = finrank ℝ (S x) ∧
      finrank ℝ (bounded C.lift.symm) = finrank ℝ (U x) := by
  obtain ⟨R',hc,hs⟩ := smooth_auxiliary I R
  have hr : ContinuousMetric (I := I) (M := M) R := hR
  obtain ⟨K,hk⟩ := comparable hr hc
  exact ranks_for_metric hf hi hc hs (hk.splitting_of A) C x

theorem translations_of_line_at (x : M) (hx : finrank ℝ (S x) = 1)
    (C : TorusClassification f n Δ r) (g : Δ) :
    ∃ v : RealCoords n, ∀ y : RealCoords n, C.action g (modOne y) = modOne (y + v) :=
  C.translations_of_rank_le_one ((A.model_ranks hf hi C x).1.trans hx).le g

end AnosovSplitting
end OneSided
