module

public import OneSided.BundleMetricRate
public import OneSided.PowerLengths

/-!
# Pointwise good lengths under a change of Riemannian metric

A single good positive length for each point and each tolerance is enough.
Concatenation gives arbitrarily long good segments, so the comparison cost
for the two metrics is paid only once, at the ends of the whole segment.
-/

@[expose] public section
noncomputable section
open Manifold Bundle Filter Topology Real
namespace OneSided.BundleMetric

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M]
    {f : M ≃ₜ M} {R R' : Metric I M} {K : ℝ}
    {hf : MDifferentiable I I f} {hi : MDifferentiable I I f.symm}

def atPoint (R : Metric I M) (hf : MDifferentiable I I f) (hi : MDifferentiable I I f.symm)
    (n : ℕ) (x : M) : ℝ :=
  let _ : Metric I M := R
  FiberCocycle.condition (stableSpace.restriction hf hi n x)

def localLengths (R : Metric I M) (hf : MDifferentiable I I f) (hi : MDifferentiable I I f.symm) :
    Prop :=
  let _ : Metric I M := R
  stableSpace.LocalLengths hf hi

theorem atPoint_nonneg (R : Metric I M) (n : ℕ) (x : M) : 0 ≤ atPoint R hf hi n x := by
  let _ : Metric I M := R
  change 0 ≤ FiberCocycle.condition (stableSpace.restriction hf hi n x)
  unfold FiberCocycle.condition
  positivity

theorem atPoint_le_iff (R : Metric I M) (n : ℕ) (x : M) {C : ℝ} (hC : 0 ≤ C) :
    atPoint R hf hi n x ≤ C ↔
      ∀ u ∈ contracting R f x, ∀ v ∈ contracting R f x,
      len R (f^[n] x) (mfderiv I I (f^[n]) x u) * len R x v ≤
        C * (len R x u * len R (f^[n] x) (mfderiv I I (f^[n]) x v)) := by
  let _ : Metric I M := R
  rw [show atPoint R hf hi n x = FiberCocycle.condition (stableSpace.restriction hf hi n x)
    from rfl, FiberCocycle.condition_le_iff_stretch _ hC]
  exact ⟨fun h u hu v hv ↦ h ⟨u,hu⟩ ⟨v,hv⟩,fun h u v ↦ h u u.property v v.property⟩

theorem Comparable.atPoint_le (h : Comparable R R' K) (n : ℕ) (x : M) :
    atPoint R' hf hi n x ≤ K^4 * atPoint R hf hi n x := by
  have h₀ := atPoint_nonneg (hf := hf) (hi := hi) R n x
  apply (atPoint_le_iff R' n x (by positivity)).mpr
  intro u hu v hv
  rw [← h.contracting_eq f x] at hu hv
  apply h.four_lengths _ _ _ _ h₀
  exact (atPoint_le_iff (hf := hf) (hi := hi) R n x h₀).mp le_rfl u hu v hv

theorem Comparable.localLengths_of (h : Comparable R R' K) (hs : localLengths R hf hi) :
    localLengths R' hf hi := by
  intro x ε hε
  obtain ⟨k,hk⟩ := exists_nat_gt (log (K^4) / (ε / 2))
  have hε' : 0 < ε / 2 := half_pos hε
  have hl : ∃ n : ℕ, k < n ∧ atPoint R hf hi n x ≤ exp (ε/2 * n) := by
    let _ : Metric I M := R
    exact stableSpace.LocalLengths.long hs x hε' k
  obtain ⟨n, hn, hb⟩ := hl
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_le k).trans_lt hn
  have hC : log (K^4) < ε/2 * n := by
    rw [mul_comm]
    exact (div_lt_iff₀ hε').mp (hk.trans (Nat.cast_lt.mpr hn))
  refine ⟨n,(Nat.zero_le k).trans_lt hn,?_⟩
  change log (atPoint R' hf hi n x) < ε * n
  rcases (atPoint_nonneg (hf := hf) (hi := hi) R' n x).eq_or_lt with hz|hp
  · rw [← hz, log_zero]
    exact mul_pos hε hn'
  have hK : 0 < K := zero_lt_one.trans_le h.one_le
  refine (log_lt_iff_lt_exp hp).mpr ((h.atPoint_le n x).trans_lt ?_)
  calc
    _ ≤ K^4 * exp (ε/2 * n) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ < exp (ε/2 * n) * exp (ε/2 * n) :=
      mul_lt_mul_of_pos_right ((log_lt_iff_lt_exp (by positivity : 0 < K^4)).mp hC) (exp_pos _)
    _ = exp (ε*n) := by rw [← exp_add]; congr 1; ring

theorem Comparable.localLengths_iff (h : Comparable R R' K) :
    localLengths R hf hi ↔ localLengths R' hf hi :=
  ⟨h.localLengths_of, h.symm.localLengths_of⟩

end OneSided.BundleMetric
