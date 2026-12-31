module

public import OneSided.AnosovCharts
public import OneSided.FrameHolder
public import OneSided.FrameRegularity
public import OneSided.ReverseSplitting

/-!
# Transitivity from the original map and a compact adapted atlas

Use only the derivative regularity of the given charts and the
horizontal estimates of the original map. The selected power and its
chart estimates are consequences. Equation (1.1) refers to the
norms induced by the original metric on the contracting subspaces.
-/

@[expose] public section
open Manifold Function Filter Bundle Topology Set
namespace OneSided.AnosovSplitting

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [RiemannianBundle (fun x : M => TangentSpace I x)]
    {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    [CompactSpace M] [ConnectedSpace M] {T E V : Type} [MetricSpace T] [CompactSpace T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {F : FrameAtlas M T E V} (A : AnosovSplitting I f S U)
    (hf : ContMDiff I I 1 f) (hi : ContMDiff I I 1 f.symm)
    (adapt : F.Adapted I S U) (smooth : F.Smooth I)
    [IsManifold I 1 M] (param : F.JointParam I) (G : F.Horizontal f)

include A hf hi adapt smooth param G

theorem charts : ∀ᶠ n : ℕ in atTop,
    ∃ (B : BlockCharts (power f n) E V) (J : M → M → E ≃ₗᵢ[ℝ] E),
      Nonempty (B.HolderChords J) ∧ B.LocalCoordinates I ∧ B.HorizontalNorm I :=
  A.eventual_charts hf hi adapt smooth
    (fun n _ => smooth.joint_iterate hf param n)
    (fun _ hn => G.horizontal_power adapt smooth hf (smooth.joint hf param) A.unstable hn)

variable [FiniteDimensional ℝ W]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]

theorem transitive (rate : stableSpace.Equation11 (hf.mdifferentiable one_ne_zero)
      (hi.mdifferentiable one_ne_zero)) : Transitive f := by
  obtain ⟨n,hn⟩ := (A.eventual_transitive hf hi adapt smooth
    (fun n _ => smooth.joint_iterate hf param n)
    (fun _ hn => G.horizontal_power adapt smooth hf (smooth.joint hf param) A.unstable hn)
    rate).exists
  exact of_iterate (N := n) hn

end OneSided.AnosovSplitting
