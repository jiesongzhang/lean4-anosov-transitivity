module

public import OneSided.AnosovSplitting
public import OneSided.FrameCriterion
public import OneSided.StablePowers

/-!
# From exponential tangent estimates to the local criterion

Adapt a positive power to the given metric. The distortion limit is
still that of the original dynamics. The spaces contracting along
multiples of the selected time are the original stable spaces.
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
    (joint : ∀ n, 0 < n → F.Joint (power f n))
    (horizontal : ∀ n, 0 < n → Nonempty (F.Horizontal (power f n)))

include A hf hi adapt smooth joint horizontal

theorem eventual_charts : ∀ᶠ n : ℕ in atTop,
    ∃ (B : BlockCharts (power f n) E V) (J : M → M → E ≃ₗᵢ[ℝ] E),
      Nonempty (B.HolderChords J) ∧ B.LocalCoordinates I ∧ B.HorizontalNorm I := by
  filter_upwards [A.powers (hf.mdifferentiable one_ne_zero),eventually_gt_atTop 0] with n ha hn
  obtain ⟨_,h⟩ := ha
  exact adapt.realize smooth (horizontal n hn).some (joint n hn)
    (hf.iterate n) (hi.iterate n) h

variable [FiniteDimensional ℝ W] [IsManifold I 1 M]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]

theorem eventual_transitive
    (rate : stableSpace.Equation11 (hf.mdifferentiable one_ne_zero)
      (hi.mdifferentiable one_ne_zero)) : ∀ᶠ n : ℕ in atTop, Transitive (power f n) := by
  filter_upwards [A.eventual_charts hf hi adapt smooth joint horizontal,
    eventually_gt_atTop 0] with n h hn
  obtain ⟨B,_,⟨G⟩,hc,hm⟩ := h
  exact B.transitive_of_riemannian G hc hm (hf.iterate n) (hi.iterate n)
    (rate.power hf hn)

end OneSided.AnosovSplitting
