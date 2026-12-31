module

public import OneSided.AnosovMixing
public import OneSided.CenteredTransitivity

/-!
# Original-time mixing for local chart data

The local stretch test takes place in the subspaces of the specified
Anosov splitting. Failure of mixing forces a single point with a
positive lower bound on the distortion exponent at every positive time.
-/

@[expose] public section
open Manifold Function Filter Bundle Topology Set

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

theorem mixing (rate : stableSpace.Equation11 (hf.mdifferentiable one_ne_zero)
      (hi.mdifferentiable one_ne_zero)) : Mixing f := by
  obtain ⟨F,ha',hs,hj',⟨G⟩⟩ := C.realize h hj hl A ha hp hd
  exact A.mixing hf hi ha' hs hj' G rate

theorem prescribed_periods [Nontrivial M] (rate : stableSpace.Equation11 (hf.mdifferentiable one_ne_zero)
      (hi.mdifferentiable one_ne_zero))
    {O : Set M} (ho : IsOpen O) (hne : O.Nonempty) :
    ∀ᶠ n : ℕ in atTop, ∃ p ∈ O, minimalPeriod f p = n := by
  obtain ⟨F,ha',hs,hj',⟨G⟩⟩ := C.realize h hj hl A ha hp hd
  exact A.prescribed_periods hf hi ha' hs hj' G rate ho hne

omit [FiniteDimensional ℝ W] in
theorem equation11_of_lengths (lengths : stableSpace.LocalLengths
    (hf.mdifferentiable one_ne_zero) (hi.mdifferentiable one_ne_zero)) :
    stableSpace.Equation11 (hf.mdifferentiable one_ne_zero) (hi.mdifferentiable one_ne_zero) := by
  obtain ⟨F,ha',hs,hj',⟨G⟩⟩ := C.realize h hj hl A ha hp hd
  exact A.equation11_of_lengths hf hi ha' hs hj' G lengths

theorem obstruction (hm : ¬ Mixing f) :
    ∃ x : M, ∃ ε > (0 : ℝ), ∀ n : ℕ, 0 < n →
      ε * n ≤ Real.log (FiberCocycle.condition (stableSpace.restriction
        (hf.mdifferentiable one_ne_zero) (hi.mdifferentiable one_ne_zero) n x)) := by
  have hn : ¬ stableSpace.LocalLengths (hf.mdifferentiable one_ne_zero)
      (hi.mdifferentiable one_ne_zero) := fun l =>
    hm (C.mixing h hj hl A ha hp hd hf hi (C.equation11_of_lengths h hj hl A ha hp hd hf hi l))
  unfold stableSpace.LocalLengths at hn
  push Not at hn
  exact hn

/-- A forward test on pairs of stable tangent vectors at the same
point, with no common observation time required. -/
theorem mixing_of_local_stretch
    (good : ∀ x : M, ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧
      ∀ u ∈ S x, ∀ v ∈ S x, ‖mfderiv I I (f^[n]) x u‖ * ‖v‖ ≤
        Real.exp (ε * n) * (‖u‖ * ‖mfderiv I I (f^[n]) x v‖)) : Mixing f := by
  by_contra hm
  obtain ⟨x,ε,hε,hbound⟩ := C.obstruction h hj hl A ha hp hd hf hi hm
  obtain ⟨n,hn,hgood⟩ := good x (ε/2) (half_pos hε)
  let L := stableSpace.restriction (hf.mdifferentiable one_ne_zero)
    (hi.mdifferentiable one_ne_zero) n x
  rw [A.stable_eq x] at hgood
  have he : FiberCocycle.condition L ≤ Real.exp (ε/2*n) :=
    (FiberCocycle.condition_le_iff_stretch L (Real.exp_pos _).le).mpr
      (fun u v => hgood u.val u.property v.val v.property)
  have hs : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlb : ε * n ≤ Real.log (FiberCocycle.condition L) := hbound n hn
  have hpos : 0 < FiberCocycle.condition L := by
    have hnneg : 0 ≤ FiberCocycle.condition L  :=
      mul_nonneg (norm_nonneg L.toContinuousLinearMap) (norm_nonneg L.symm.toContinuousLinearMap)
    exact hnneg.lt_of_ne (fun hzero => by
      rw [← hzero,Real.log_zero] at hlb
      exact (mul_pos hε hs).not_ge hlb)
  exact ((mul_lt_mul_of_pos_right (half_lt_self hε) hs).trans_le hlb).not_ge
    ((Real.log_le_iff_le_exp hpos).mpr he)

end OneSided.CenteredFamily
