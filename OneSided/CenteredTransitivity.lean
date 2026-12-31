module

public import OneSided.CenteredAtlas
public import OneSided.AnosovTransitivity

/-!
# The one-sided criterion without a uniform chart radius

These inputs describe the original manifold and germs at the zero
section. The exponential estimates can start with any positive
constant. The distortion condition involves only the stable derivative.
-/

@[expose] public section
open Manifold Function Topology Filter Set Metric Bundle

namespace OneSided.CenteredFamily
variable {W H M T E V : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [MetricSpace T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : M ≃ₜ M} (C : CenteredFamily M T E V)
    {log : ∀ x : M, M → TangentSpace I x}
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [CompactSpace T]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [IsManifold I 1 M]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    (h : C.Smooth I) (hj : C.JointParam I) (hl : C.CommonLog I log)
    [CompactSpace M] [ConnectedSpace M] [FiniteDimensional ℝ W]
    {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (A : AnosovSplitting I f S U) (ha : C.Adapted I S U)
    (hp : A.ProjectedLog E log) (hd : C.RegularRow I log f)
    (hf : ContMDiff I I 1 f) (hi : ContMDiff I I 1 f.symm)

include h hj hl A ha hp hd hf hi

theorem transitive (rate : stableSpace.Equation11 (hf.mdifferentiable one_ne_zero)
      (hi.mdifferentiable one_ne_zero)) : Transitive f := by
  obtain ⟨F,ha',hs,hj',⟨G⟩⟩ := C.realize h hj hl A ha hp hd
  exact A.transitive hf hi ha' hs hj' G rate

omit [FiniteDimensional ℝ W] in
/-- If one actual stable fiber is a line, its exponent spread
vanishes without any additional hypothesis on either direction. -/
theorem transitive_of_line (x : M) (hx : Module.finrank ℝ (S x) = 1) : Transitive f := by
  obtain ⟨F,ha',hs,hj',⟨G⟩⟩ := C.realize h hj hl A ha hp hd
  obtain ⟨p,hp'⟩ := F.onto x
  have hd₁ := (ha'.stableFrame hs p).toLinearEquiv.finrank_eq
  rw [hp',hx] at hd₁
  obtain ⟨n,B,_,⟨g⟩,hc,hm⟩ := (A.charts hf hi ha' hs hj' G).exists
  exact of_iterate (N := n) (B.transitive_of_stable_line g hc hm (hf.iterate n) hd₁)

end OneSided.CenteredFamily
