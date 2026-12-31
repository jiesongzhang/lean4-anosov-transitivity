module

public import OneSided.BundleMetricNorm
public import OneSided.AnosovSplitting

/-!
# Independence of the contracting directions and hyperbolic splitting

The metric changes the multiplicative constant in the Anosov estimates
by at most the square of the comparison constant. It does not change the
exponential rate or the invariant spaces.
-/

@[expose] public section
open Manifold Bundle Filter Topology Function
namespace OneSided.BundleMetric

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M]
    {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    {R R' : Metric I M} {K : ℝ}

def contracting (R : Metric I M) (f : M ≃ₜ M) (x : M) : Set (TangentSpace I x) :=
  let _ : Metric I M := R
  stableVectors I f x

def splitting (R : Metric I M) (f : M ≃ₜ M) (S U : ∀ x : M, Submodule ℝ (TangentSpace I x)) :
    Prop :=
  let _ : Metric I M := R
  AnosovSplitting I f S U

theorem Dominates.contracting_subset (h : Dominates R R' K) (f : M ≃ₜ M) (x : M) :
    contracting R f x ⊆ contracting R' f x := by
  intro v hv
  let D (n : ℕ) := mfderiv I I (f^[n]) x v
  change Tendsto (fun n => len R (f^[n] x) (D n)) atTop (𝓝 0) at hv
  change Tendsto (fun n => len R' (f^[n] x) (D n)) atTop (𝓝 0)
  have ht := hv.const_mul K
  rw [mul_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => len_nonneg _ _ _) (fun _ => h _ _)

namespace Comparable

theorem symm (h : Comparable R R' K) : Comparable R' R K :=
  ⟨h.one_le,h.lower,h.upper⟩

theorem contracting_eq (h : Comparable R R' K) (f : M ≃ₜ M) (x : M) :
    contracting R f x = contracting R' f x :=
  Set.Subset.antisymm (h.upper.contracting_subset f x) (h.lower.contracting_subset f x)

theorem transfer (h : Comparable R R' K) {x y : M}
    {v : TangentSpace I x} {w : TangentSpace I y}
    {a : ℝ} (ha : 0 ≤ a) (hv : len R x v ≤ a * len R y w) :
    len R' x v ≤ K^2 * a * len R' y w := by
  have hk := zero_le_one.trans h.one_le
  calc
    _ ≤ K * len R x v := h.upper _ _
    _ ≤ K * (a * (K * len R' y w)) :=
      mul_le_mul_of_nonneg_left (hv.trans (mul_le_mul_of_nonneg_left (h.lower _ _) ha)) hk
    _ = _ := by ring

theorem splitting_of (h : Comparable R R' K) (A : splitting R f S U) :
    splitting R' f S U := by
  obtain ⟨hs,hf,hi,C,q,hC,hq,hq',hb⟩ := A
  have hK := zero_lt_one.trans_le h.one_le
  refine ⟨hs,hf,hi,K^2*C,q,by positivity,hq,hq',?_⟩
  intro n x
  rw [mul_assoc]
  constructor
  · intro v hv
    exact h.transfer (a := C*q^n) (by positivity) ((hb n x).1 v hv)
  · intro v hv
    exact h.transfer (a := C*q^n) (by positivity) ((hb n x).2 v hv)

theorem splitting_iff (h : Comparable R R' K) :
    splitting R f S U ↔ splitting R' f S U :=
  ⟨h.splitting_of,h.symm.splitting_of⟩

end Comparable
end OneSided.BundleMetric

