module

public import OneSided.SpectrumBridgeIterate
public import OneSided.CenteredTransitivity

/-!
# The stable spectrum in the Anosov criterion

The geometric inputs on the dynamical system are the same as in the
transitivity criterion. Only the model, the conjugacy on a single
intrinsic leaf and a dimension equality are additionally required.
-/

@[expose] public section

open Function Manifold Bundle MeasureTheory Filter
namespace OneSided
open SpectrumBridge

namespace AnosovSplitting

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

variable [FiniteDimensional ℝ W]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]

variable [Nontrivial M] {N : ℕ} (D : PathAtlas (power f N)) (hN : 0 < N) {x : M} (hx : f x = x)
    {Z : Type*} [Group Z] [MetricSpace Z] [ProperSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [IsTopologicalGroup Z] [IsIsometricSMul Z Z]
    {L : Z ≃* Z} {μ : Measure Z} [μ.IsHaarMeasure] {d : ℕ} {σ : Fin d → ℂ}
    (P : OrbitLeaf D x ≃ₜ Z) (hL : ∀ v, (P.symm (L v)).pt = f (P.symm v).pt)
    (hP : Coarse P) (hQ : Coarse P.symm) (seg : HasSegments Z)
    (R : LogChart L μ σ) (hd : Module.finrank ℝ E = d)

include D hN hx P hL hP hQ seg R hd

/-- A single strictly contracting modulus for all the stable roots
of the original model, under (1.1) for the original derivative. -/
theorem one_circle
    (rate : stableSpace.Equation11 (hf.mdifferentiable one_ne_zero)
      (hi.mdifferentiable one_ne_zero)) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ i, ‖σ i‖ = r := by
  obtain ⟨k,hk,B,J,⟨g⟩,hc,hm⟩ := ((eventually_gt_atTop 0).and
    (A.charts hf hi adapt smooth param G)).exists
  have hr : B.RegularCharts I := by
    obtain ⟨δ,hδ,h⟩ := hc
    exact ⟨δ,hδ,fun y z h' => (h y z h').contMDiffAt⟩
  exact hr.one_circle_of_power hk g hm hf hi D hN hx P hL hP hQ seg R hd rate

end AnosovSplitting

namespace CenteredFamily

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

variable [Nontrivial M] {N : ℕ} (D : PathAtlas (power f N)) (hN : 0 < N) {x : M} (hx : f x = x)
    {Z : Type*} [Group Z] [MetricSpace Z] [ProperSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [IsTopologicalGroup Z] [IsIsometricSMul Z Z]
    {L : Z ≃* Z} {μ : Measure Z} [μ.IsHaarMeasure] {d : ℕ} {σ : Fin d → ℂ}
    (P : OrbitLeaf D x ≃ₜ Z) (hL : ∀ v, (P.symm (L v)).pt = f (P.symm v).pt)
    (hP : Coarse P) (hQ : Coarse P.symm) (seg : HasSegments Z)
    (R : LogChart L μ σ) (hdim : Module.finrank ℝ E = d)

include D hN hx P hL hP hQ seg R hdim

/-- The centered formulation does not assume a common radius for
the germ charts or an a priori one-step metric contraction. -/
theorem one_circle
    (rate : stableSpace.Equation11 (hf.mdifferentiable one_ne_zero)
      (hi.mdifferentiable one_ne_zero)) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ i, ‖σ i‖ = r := by
  obtain ⟨F,ha',hs,hj',⟨G⟩⟩ := C.realize h hj hl A ha hp hd
  exact A.one_circle hf hi ha' hs hj' G D hN hx P hL hP hQ seg R hdim rate

end CenteredFamily
end OneSided
