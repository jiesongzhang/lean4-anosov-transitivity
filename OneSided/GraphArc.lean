module

public import SmoothDynamics.StableGraph
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Topology.UnitInterval

/-!
# Stable graph arcs and their chart images

The projection from the forward-bounded set onto the first factor is
isometric for the product maximum metric. Lifting an affine segment gives
an arc with the exact endpoint speed. We also keep the whole arc inside
the chart domain before using the chart's Lipschitz estimate.
-/

@[expose] public section

open SmoothDynamics.StableGraph Set Metric unitInterval
open scoped NNReal

namespace OneSided

variable {S U : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S]
  [MetricSpace U] [CompleteSpace U] {F : S × U → S × U} {q : ℝ≥0} {z w : S × U}

/-- Affine interpolation in the first factor lifts to a minimizing arc on the graph. -/
theorem graph_arc (hf : IsCrossContracting F q) (hz : z ∈ boundedSet F) (hw : w ∈ boundedSet F) :
    ∃ c : I → S × U, c 0 = z ∧ c 1 = w ∧ (∀ t, c t ∈ boundedSet F) ∧
      ∀ s t, dist (c s) (c t) = dist z w * dist s t := by
  have : Nonempty U := ⟨z.2⟩
  obtain ⟨v,_,hv⟩ := hf.exists_graph
  let l (t : I) := AffineMap.lineMap z.1 w.1 (t : ℝ)
  let c (t : I) := (l t, v (l t))
  have hc (t : I) : c t ∈ boundedSet F := (hv _).mpr rfl
  refine ⟨c, ?_, ?_, hc, ?_⟩
  · simp [c, l, ← (hv z).mp hz]
  · simp [c, l, ← (hv w).mp hw]
  intro s t
  rw [hf.dist_eq (hc s) (hc t), hf.dist_eq hz hw]
  exact (dist_lineMap_lineMap z.1 w.1 (s : ℝ) (t : ℝ)).trans (mul_comm _ _)

/-- Every iterate of the same arc contracts at the graph rate. -/
theorem graph_orbit_arc (hf : IsCrossContracting F q)
    (hz : z ∈ boundedSet F) (hw : w ∈ boundedSet F) :
    ∃ c : I → S × U, c 0 = z ∧ c 1 = w ∧ (∀ t, c t ∈ boundedSet F) ∧
      ∀ (n : ℕ) (s t : I), dist (F^[n] (c s)) (F^[n] (c t)) ≤
        (q : ℝ)^n * dist z w * dist s t := by
  obtain ⟨c,hz',hw',hc,h⟩ := graph_arc hf hz hw
  refine ⟨c,hz',hw',hc,fun n s t => ?_⟩
  have hle := hf.dist_iterate_le (hc s) (hc t) n
  rwa [← hf.dist_eq (hc s) (hc t),h,← mul_assoc] at hle

/-- An arc in a graph patch gives an ambient arc under any local Lipschitz chart. -/
theorem graph_arc_image (hf : IsCrossContracting F q)
    (hz : z ∈ boundedSet F) (hw : w ∈ boundedSet F)
    {M : Type*} [MetricSpace M] {r : ℝ} {A : ℝ≥0} {φ : S × U → M}
    (hr : dist z w < r) (hφ : LipschitzOnWith A φ (ball z r)) :
    ∃ c : I → M, c 0 = φ z ∧ c 1 = φ w ∧
      (∀ t, c t ∈ φ '' (boundedSet F ∩ ball z r)) ∧
      ∀ s t, dist (c s) (c t) ≤ (A : ℝ) * dist z w * dist s t := by
  obtain ⟨c,hz',hw',hc,h⟩ := graph_arc hf hz hw
  have hball (t : I) : c t ∈ ball z r := by
    have he := h t 0
    rw [hz'] at he
    have ht : dist t (0 : I) ≤ 1 := by
      change dist (t : ℝ) 0 ≤ 1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg t.2.1]
      exact t.2.2
    exact mem_ball.mpr (he.trans_lt ((mul_le_of_le_one_right dist_nonneg ht).trans_lt hr))
  refine ⟨φ ∘ c, congrArg φ hz', congrArg φ hw',
    fun t => ⟨c t,⟨hc t,hball t⟩,rfl⟩, fun s t => ?_⟩
  have hle := hφ.dist_le_mul _ (hball s) _ (hball t)
  rwa [h,← mul_assoc] at hle

end OneSided
