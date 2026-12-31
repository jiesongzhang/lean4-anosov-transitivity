module

public import OneSided.LocalLengthMetric
public import OneSided.BundleMetric
public import OneSided.BundleHolderAlpha

/-!
# Uniform distortion from the C¹ Hölder derivative hypothesis

Each tolerance and each initial point may have its own good positive
length. There is no prior bound on these lengths. A continuous tangent
metric suffices for the implication to (1.1).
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
    (hf : COneHolder I f) (hi : MDifferentiable I I f.symm)
    {R : Metric I M} (hc : ContinuousMetric R) (hs : SmoothMetric I R)
    (A : splitting R f S U)
    (hlong : localLengths R (hf.c1.mdifferentiable one_ne_zero) hi)

include hf hi hc hs A hlong

set_option backward.isDefEq.respectTransparency false in
theorem uniform_of_local_holder :
    rate R (hf.c1.mdifferentiable one_ne_zero) hi := by
  let _ : Metric I M := R
  let _ : IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x) := hc
  let _ : IsContMDiffRiemannianBundle I ∞ W (fun x : M => TangentSpace I x) := hs
  change AnosovSplitting I f S U at A
  have h₁ := hf.c1
  have h₂ := (hf.inverse hi).c1
  have hsplit := A.split
  have hstable := A.stable
  have hunstable := A.unstable
  have hbounds := A.bounds
  let _ : MetricSpace M := pathMetric hc
  let _ : IsRiemannianManifold I M := riemannian_pathMetric hc
  have A' : AnosovSplitting I f S U := ⟨hsplit,hstable,hunstable,hbounds⟩
  obtain ⟨T,E,V,_,_,_,_,_,_,_,_,C,log,h,hj,hl,ha,frames,smoothLog,hd⟩ :=
    A'.localCharts_alpha hf hi
  have hp := A'.projectedLog_of_holder (A'.holderProjection_of_frames frames) smoothLog
  have hu := C.equation11_of_lengths h hj hl A' ha hp hd h₁ h₂ hlong
  exact hu

end OneSided.BundleMetric

namespace OneSided.AnosovSplitting
open BundleMetric

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [R : RiemannianBundle (fun x : M => TangentSpace I x)]
    [hR : IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [CompactSpace M] [ConnectedSpace M]
    {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (A : AnosovSplitting I f S U)
    (hf : COneHolder I f) (hi : MDifferentiable I I f.symm)

include A hf hi

theorem equation11_of_local_holder
    (hl : stableSpace.LocalLengths (hf.c1.mdifferentiable one_ne_zero)
      hi) :
    stableSpace.Equation11 (hf.c1.mdifferentiable one_ne_zero) hi := by
  obtain ⟨R',hc,hs⟩ := smooth_auxiliary I R
  have hr : ContinuousMetric (I := I) (M := M) R := hR
  obtain ⟨K,hk⟩ := comparable hr hc
  apply (BundleMetric.equation11_iff hf.c1 ((hf.inverse hi).c1) hr hc
    (hf := hf.c1.mdifferentiable one_ne_zero) (hi := hi)).mpr
  exact uniform_of_local_holder hf hi hc hs (hk.splitting_of A) (hk.localLengths_of hl)

theorem equation11_of_liminf_holder
    (hl : ∀ x : M, Filter.liminf (fun n : ℕ =>
      Real.log (FiberCocycle.condition (stableSpace.restriction
        (hf.c1.mdifferentiable one_ne_zero) hi n x)) / n)
          Filter.atTop = 0) :
    stableSpace.Equation11 (hf.c1.mdifferentiable one_ne_zero) hi :=
  A.equation11_of_local_holder hf hi
    (stableSpace.localLengths_of_liminf hf.c1 ((hf.inverse hi).c1) hl)


/-- A statement on tangent vectors alone. Each length may depend on both the
accuracy and the starting point. There is no prescribed rate of growth,
uniform bound on the lengths, or recurrence hypothesis. -/
theorem equation11_of_vectors_holder
    (hl : ∀ x : M, ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧
      ∀ u ∈ S x, ∀ v ∈ S x,
        ‖mfderiv I I (f^[n]) x u‖ * ‖v‖ ≤
          Real.exp (ε * n) * (‖u‖ * ‖mfderiv I I (f^[n]) x v‖)) :
    stableSpace.Equation11 (hf.c1.mdifferentiable one_ne_zero) hi := by
  apply A.equation11_of_local_holder hf hi
  intro x ε hε
  obtain ⟨n,hn,h⟩ := hl x (ε / 2) (by positivity)
  refine ⟨n,hn,?_⟩
  rw [A.stable_eq] at h
  let D := stableSpace.restriction (hf.c1.mdifferentiable one_ne_zero) hi n x
  have hu : FiberCocycle.condition D ≤ Real.exp (ε / 2 * n) := by
    apply (FiberCocycle.condition_le_iff_stretch D (Real.exp_pos _).le).mpr
    intro u v
    exact h u u.property v v.property
  change Real.log (FiberCocycle.condition D) < _
  by_cases hp : 0 < FiberCocycle.condition D
  · have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    exact ((Real.log_le_iff_le_exp hp).mpr hu).trans_lt
      (mul_lt_mul_of_pos_right (half_lt_self hε) hn')
  · have hz : FiberCocycle.condition D = 0 := le_antisymm (le_of_not_gt hp)
      (by unfold FiberCocycle.condition; positivity)
    rw [hz,Real.log_zero]
    positivity

end OneSided.AnosovSplitting
