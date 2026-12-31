module

public import OneSided.AnosovTransitivity
public import OneSided.PowerLengths

/-!
# Mixing and all sufficiently large least periods

The proof first returns to the original time scale for shadowing and
expansivity. This matters for the assertion on least periods. A result
only about periods of the selected power would lose information.
-/

@[expose] public section
open Manifold Filter Function Topology Bundle Set

namespace OneSided

theorem topologicalAnosov_of_power {M : Type} [MetricSpace M] [CompactSpace M]
    {f : M ≃ₜ M} {n : ℕ} (hn : 0 < n)
    (h : Dynamics.IsTopologicalAnosov (power f n)) : Dynamics.IsTopologicalAnosov f := by
  have e : power f n = f ^ n := Homeomorph.ext fun x =>
    (Dynamics.homeomorph_pow_eq_iterate f n x).symm
  rw [e] at h
  exact ⟨(Dynamics.isTwoSidedExpansive_pow_iff_of_compactSpace hn).mp h.1,
    Dynamics.HasTwoSidedShadowing.of_pow hn h.2⟩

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

theorem topological : Dynamics.IsTopologicalAnosov f := by
  obtain ⟨n,hn,B,_,_⟩ := ((eventually_gt_atTop 0).and (A.charts hf hi adapt smooth param G)).exists
  exact topologicalAnosov_of_power hn B.topologicalAnosov

variable [FiniteDimensional ℝ W]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]

theorem mixing (rate : stableSpace.Equation11 (hf.mdifferentiable one_ne_zero)
      (hi.mdifferentiable one_ne_zero)) : Mixing f :=
  mixing_of_shadowing_of_open_returns (A.topological hf hi adapt smooth param G).2
    (openReturns_of_transitive (A.transitive hf hi adapt smooth param G rate))

theorem dense_periodic (rate : stableSpace.Equation11 (hf.mdifferentiable one_ne_zero)
      (hi.mdifferentiable one_ne_zero)) : Dense (periodicPts f) :=
  dense_periodic_of_topologicalAnosov (A.topological hf hi adapt smooth param G)
    (openReturns_of_transitive (A.transitive hf hi adapt smooth param G rate))

theorem prescribed_periods [Nontrivial M] (rate : stableSpace.Equation11 (hf.mdifferentiable one_ne_zero)
      (hi.mdifferentiable one_ne_zero))
    {O : Set M} (ho : IsOpen O) (hne : O.Nonempty) :
    ∀ᶠ n : ℕ in atTop, ∃ p ∈ O, minimalPeriod f p = n :=
  (A.mixing hf hi adapt smooth param G rate).eventually_minimalPeriod
    (cyclicShadowing_of_topologicalAnosov (A.topological hf hi adapt smooth param G)) ho hne

omit [FiniteDimensional ℝ W] in
theorem equation11_of_lengths
    (h : stableSpace.LocalLengths (hf.mdifferentiable one_ne_zero)
      (hi.mdifferentiable one_ne_zero)) :
    stableSpace.Equation11 (hf.mdifferentiable one_ne_zero) (hi.mdifferentiable one_ne_zero) := by
  obtain ⟨n,hn,B,_,⟨g⟩,hc,hm⟩ :=
    ((eventually_gt_atTop 0).and (A.charts hf hi adapt smooth param G)).exists
  obtain ⟨r,hr,hd⟩ := hc
  have hreg : B.RegularCharts I := ⟨r,hr,fun x z hz => (hd x z hz).contMDiffAt⟩
  exact hreg.equation11_of_lengths_power hn g hm hf hi h

theorem mixing_of_liminf (h : ∀ x : M, liminf (fun n : ℕ =>
    Real.log (FiberCocycle.condition (stableSpace.restriction
      (hf.mdifferentiable one_ne_zero) (hi.mdifferentiable one_ne_zero) n x)) / n) atTop = 0) :
    Mixing f :=
  A.mixing hf hi adapt smooth param G (A.equation11_of_lengths hf hi adapt smooth param G
    (stableSpace.localLengths_of_liminf hf hi h))

omit adapt smooth param G in
theorem mixing_of_unstable {R : FrameAtlas M T E V} (ha : R.Adapted I U S)
    (hs : R.Smooth I) (hp : R.JointParam I) (hg : R.Horizontal f.symm)
    (h : stableSpace.Equation11 (f := f.symm) (hi.mdifferentiable one_ne_zero)
      (hf.mdifferentiable one_ne_zero)) : Mixing f := by
  have hm := (A.reverse (hf.mdifferentiable one_ne_zero)
    (hi.mdifferentiable one_ne_zero)).mixing hi hf ha hs hp hg h
  intro Y Z hy hY hz hZ
  filter_upwards [hm Z Y hz hZ hy hY] with n hn
  obtain ⟨x,hx,hw⟩ := hn
  exact ⟨_,hw,by rwa [(show LeftInverse (⇑f) (⇑f.symm) from f.right_inv).iterate n]⟩

end AnosovSplitting
end OneSided
