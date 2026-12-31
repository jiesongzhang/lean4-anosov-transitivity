module

public import OneSided.BundleMetricDistortion

/-!
# Metric independence of equation (1.1)

In fact the entire asymptotic exponent agrees for the two metrics.
The comparison also treats zero-dimensional stable spaces, using the
same convention for the logarithm as the distortion in this project.
-/

@[expose] public section
noncomputable section
open Manifold Bundle Filter Topology Function Real
namespace OneSided.BundleMetric

private theorem log_bound {a b C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hC : 1 ≤ C) (hl : 0 ≤ log b) (he : a ≤ C * b) :
    log a ≤ log C + log b := by
  rcases ha.eq_or_lt with h|h
  · rw [← h,log_zero]
    exact add_nonneg (log_nonneg hC) hl
  have hp : 0 < b := lt_of_le_of_ne hb (by
    rintro h₀
    rw [← h₀,mul_zero] at he
    exact h.not_ge he)
  rw [← log_mul (zero_lt_one.trans_le hC).ne' hp.ne']
  exact log_le_log h he

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] {f : M ≃ₜ M} {R R' : Metric I M}
    {hf : MDifferentiable I I f} {hi : MDifferentiable I I f.symm}

def exponent (R : Metric I M) (hf : MDifferentiable I I f) (hi : MDifferentiable I I f.symm) :
    ℝ :=
  let _ : Metric I M := R
  stableSpace.exponent hf hi

def rate (R : Metric I M) (hf : MDifferentiable I I f) (hi : MDifferentiable I I f.symm) :
    Prop :=
  let _ : Metric I M := R
  stableSpace.Equation11 hf hi

variable [CompactSpace M] [Nonempty M] [IsManifold I 1 M]
    (hc : ContMDiff I I 1 f) (hd : ContMDiff I I 1 f.symm)

include hc hd

theorem limit_exponent (hR : ContinuousMetric R) :
    Tendsto (fun n : ℕ => log (distortion R hf hi n) / n) atTop (𝓝 (exponent R hf hi)) := by
  let _ : Metric I M := R
  let _ : IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x) := hR
  exact stableSpace.tendsto_exponent hc hd hf hi

theorem log_nonneg_distortion (hR : ContinuousMetric R) (n : ℕ) :
    0 ≤ log (distortion R hf hi n) := by
  let _ : Metric I M := R
  let _ : IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x) := hR
  exact stableSpace.log_Ks_nonneg hc hd n

theorem exponent_le (hR : ContinuousMetric R) (hR' : ContinuousMetric R') :
    exponent R' hf hi ≤ exponent R hf hi := by
  obtain ⟨C,hC,h⟩ := distortion_comparison hc hd hR hR' (hf := hf) (hi := hi)
  have ht : Tendsto (fun n : ℕ => log C / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hr := ht.add (limit_exponent hc hd hR (hf := hf) (hi := hi))
  rw [zero_add] at hr
  apply le_of_tendsto_of_tendsto (limit_exponent hc hd hR') hr
  refine Eventually.of_forall fun n => ?_
  dsimp only
  rw [← add_div]
  exact div_le_div_of_nonneg_right (log_bound (distortion_nonneg hc hd hR' n)
    (distortion_nonneg hc hd hR n) hC (log_nonneg_distortion hc hd hR n) (h n).1)
    (Nat.cast_nonneg _)

theorem exponent_eq (hR : ContinuousMetric R) (hR' : ContinuousMetric R') :
    exponent R hf hi = exponent R' hf hi :=
  le_antisymm (exponent_le hc hd hR' hR) (exponent_le hc hd hR hR')

theorem rate_iff_zero (hR : ContinuousMetric R) :
    rate R hf hi ↔ exponent R hf hi = 0 := by
  let _ : Metric I M := R
  let _ : IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x) := hR
  exact stableSpace.equation11_iff_exponent_zero hc hd

theorem equation11_iff (hR : ContinuousMetric R) (hR' : ContinuousMetric R') :
    rate R hf hi ↔ rate R' hf hi := by
  rw [rate_iff_zero hc hd hR,rate_iff_zero hc hd hR',exponent_eq hc hd hR hR']

end OneSided.BundleMetric

