module

public import OneSided.BundleMetricDirections
public import OneSided.StableStretch

/-!
# Uniform comparison of finite-time stable distortion

The least stretch ratio bound is the exact condition number used in
equation (1.1). Four lengths occur in that ratio. Thus the change of
metric costs at most the fourth power of the uniform comparison bound,
independently of time.
-/

@[expose] public section
noncomputable section
open Manifold Bundle Filter Topology Function
namespace OneSided.BundleMetric

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M]
    {f : M ≃ₜ M} {R R' : Metric I M} {K : ℝ}

def distortion (R : Metric I M) (hf : MDifferentiable I I f) (hi : MDifferentiable I I f.symm)
    (n : ℕ) : ℝ :=
  let _ : Metric I M := R
  stableSpace.Ks hf hi n

theorem Comparable.four_lengths (h : Comparable R R' K) {x y : M}
    (a d : TangentSpace I y) (b c : TangentSpace I x) {C : ℝ} (hC : 0 ≤ C)
    (he : len R y a * len R x b ≤ C * (len R x c * len R y d)) :
    len R' y a * len R' x b ≤ K^4 * C * (len R' x c * len R' y d) := by
  have hk := zero_le_one.trans h.one_le
  have h₁ := mul_le_mul (h.upper y a) (h.upper x b) (len_nonneg _ _ _)
    (mul_nonneg hk (len_nonneg _ _ _))
  have h₂ := mul_le_mul (h.lower x c) (h.lower y d) (len_nonneg _ _ _)
    (mul_nonneg hk (len_nonneg _ _ _))
  calc
    _ ≤ (K * len R y a) * (K * len R x b) := h₁
    _ = K^2 * (len R y a * len R x b) := by ring
    _ ≤ K^2 * (C * (K * len R' x c * (K * len R' y d))) :=
      mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left h₂ hC)) (sq_nonneg _)
    _ = _ := by ring

variable [CompactSpace M] [Nonempty M] [IsManifold I 1 M]
    (hc : ContMDiff I I 1 f) (hd : ContMDiff I I 1 f.symm)
    {hf : MDifferentiable I I f} {hi : MDifferentiable I I f.symm}

include hc hd

theorem distortion_nonneg (hR : ContinuousMetric R) (n : ℕ) :
    0 ≤ distortion R hf hi n := by
  let _ : Metric I M := R
  let _ : IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x) := hR
  exact stableSpace.Ks_nonneg hc hd n

theorem distortion_le_iff (hR : ContinuousMetric R) {C : ℝ} (hC : 0 ≤ C) (n : ℕ) :
    distortion R hf hi n ≤ C ↔
      ∀ x, ∀ u ∈ contracting R f x, ∀ v ∈ contracting R f x,
      len R (f^[n] x) (mfderiv I I (f^[n]) x u) * len R x v ≤
        C * (len R x u * len R (f^[n] x) (mfderiv I I (f^[n]) x v)) := by
  let _ : Metric I M := R
  let _ : IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x) := hR
  exact stableSpace.Ks_le_iff hc hd hC n

theorem Comparable.distortion_le (h : Comparable R R' K)
    (hR : ContinuousMetric R) (hR' : ContinuousMetric R') (n : ℕ) :
    distortion R' hf hi n ≤ K^4 * distortion R hf hi n := by
  have h₀ := distortion_nonneg hc hd hR (hf := hf) (hi := hi) n
  apply (distortion_le_iff hc hd hR' (by positivity) n).mpr
  intro x u hu v hv
  have he := h.contracting_eq f x
  rw [← he] at hu hv
  apply h.four_lengths _ _ _ _ h₀
  exact (distortion_le_iff hc hd hR (hf := hf) (hi := hi) h₀ n).mp le_rfl x u hu v hv

theorem distortion_comparison (hR : ContinuousMetric R) (hR' : ContinuousMetric R') :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n, distortion R' hf hi n ≤ C * distortion R hf hi n ∧
      distortion R hf hi n ≤ C * distortion R' hf hi n := by
  obtain ⟨K,h⟩ := comparable hR hR'
  exact ⟨K^4,one_le_pow₀ h.one_le,fun n =>
    ⟨h.distortion_le hc hd hR hR' n,h.symm.distortion_le hc hd hR' hR n⟩⟩

end OneSided.BundleMetric

