module

public import OneSided.UnstableRegularTrivialization
public import OneSided.UnstableRegularAnosov
public import OneSided.StatementA
public import OneSided.BundleHolderAlphaPositive

/-!
# Local regularity, §2

The same family of product boxes gives uniform holonomy estimates for
all stable plaques. In normalized coordinates the absolute Jacobians
tend uniformly to one as the unstable legs shrink. The unstable bundle
has jointly C¹ local frames and C¹ ambient trivializations. The
one-dimensional case of the stable bundle follows automatically.
-/

@[expose] public section
noncomputable section
open Manifold Bundle Function Filter Set Topology
open scoped ContDiff
namespace OneSided.AnosovSplitting

open UnstableRegular

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H} [I.Boundaryless]
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [FiniteDimensional ℝ W] [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [CompactSpace M] [ConnectedSpace M]
    {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (A : AnosovSplitting I f S U)
    (hf : ContMDiff I I 2 f) (hi : ContMDiff I I 2 f.symm)
    [IsRiemannianManifold I M]
    [IsContMDiffRiemannianBundle I 1 W (fun x : M => TangentSpace I x)]

include A hf hi

/-- The local regularity lemma under the hypotheses of Theorem A. -/
theorem local_regularity_lemma (dimS : ∀ x, 2 ≤ Module.finrank ℝ (S x))
    (rate : stableSpace.Equation11 (hf.mdifferentiable (by norm_num))
      (hi.mdifferentiable (by norm_num))) (p : M) :
    HasTrivialization U p ∧ HasFrame U p ∧ RegularLeaves f (S p) := by
  have := A.nontrivial_of_stable p (lt_of_lt_of_le (by decide) (dimS p))
  exact ⟨A.unstable_trivialization hf hi rate p,A.unstable_local_frame hf hi rate p,
    (A.local_regularity hf hi rate p).2⟩

/-- A stable line at one point already gives all these conclusions, without
a distortion hypothesis. -/
theorem local_regularity_of_stable_line (x : M) (h : Module.finrank ℝ (S x) = 1) (p : M) :
    HasTrivialization U p ∧ HasFrame U p ∧ RegularLeaves f (S p) := by
  have := A.nontrivial_of_stable x (by rw [h]; exact zero_lt_one)
  have rate := A.equation11_of_line_at (hf.of_le one_le_two) (hi.of_le one_le_two) x h
  exact ⟨A.unstable_trivialization hf hi rate p,A.unstable_local_frame hf hi rate p,
    (A.local_regularity hf hi rate p).2⟩

/-- Forward unstable distortion gives the local regularity of the stable
bundle and the stable holonomies between unstable plaques. -/
theorem local_regularity_of_unstable_rate [Nontrivial M]
    (rate : A.unstableEquation11 (hf.mdifferentiable (by norm_num))
      (hi.mdifferentiable (by norm_num))) (p : M) :
    HasTrivialization S p ∧ HasFrame S p ∧ RegularLeaves f.symm (U p) := by
  have B := A.reverse (hf.mdifferentiable (by norm_num)) (hi.mdifferentiable (by norm_num))
  have h := (A.unstableEquation11_iff (hf.mdifferentiable (by norm_num))
    (hi.mdifferentiable (by norm_num)) (hf.of_le one_le_two) (hi.of_le one_le_two)).mp rate
  exact ⟨B.unstable_trivialization hi hf h p,B.unstable_local_frame hi hf h p,
    (B.local_regularity hi hf h p).2⟩

end OneSided.AnosovSplitting
