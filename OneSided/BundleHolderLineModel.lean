module

public import OneSided.BundleHolderLineGraph
public import OneSided.BundleHolderLineHolonomy

/-!
# The linear forward bounded subspace injects into a local stable graph

The universal projection is injective near the origin. Iterates on the
forward bounded subspace have uniformly bounded norms, so they project
to a single stable graph when the initial parameter is sufficiently
small.
-/

@[expose] public section
open Filter Function Metric Topology Set Module
namespace OneSided.TorusLine

variable {M E V X : Type} [MetricSpace M] [CompactSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {A : X ≃L[ℝ] X} {f : M ≃ₜ M} {q : X → M}

theorem rank_le_of_blocks (hq : IsLocalHomeomorph q) (h : Semiconj q A f)
    {j : ℕ} (B : BlockCharts (power f j) E V)
    (hm : B.HorizontalMetric) : finrank ℝ (bounded A) ≤ finrank ℝ E := by
  let Z := bounded A
  let p (z : Z) := q z.val
  have hc : Continuous p := hq.continuous.comp continuous_subtype_val
  apply graph_dimension B.stable_model.some hm p hc
  · obtain ⟨e,he,eq⟩ := hq 0
    refine ⟨Subtype.val ⁻¹' e.source,continuous_subtype_val.continuousAt
      (e.open_source.mem_nhds he),?_⟩
    intro a ha b hb h
    apply Subtype.ext
    apply e.injOn ha hb
    rw [← eq]
    exact h
  intro ε hε
  obtain ⟨δ,hδ,hq'⟩ := Metric.continuousAt_iff.mp (hq.continuous.continuousAt (x := 0)) ε hε
  obtain ⟨K,hK,hb⟩ := uniform_bound A
  filter_upwards [ball_mem_nhds (0 : Z) (div_pos hδ hK)] with z hz i
  have hsmall : dist (A^[j*i] z.val) 0 < δ := by
    rw [dist_zero_right]
    rw [mem_ball,dist_zero_right] at hz
    exact (hb z (j*i)).trans_lt ((lt_div_iff₀' hK).mp hz)
  have ht (v : Z) : (power f j)^[i] (p v) = q (A^[j*i] v.val) := by
    change (f^[j])^[i] (q v.val) = _
    rw [← iterate_mul]
    exact (h.iterate_right (j*i) v.val).symm
  rw [ht,ht,show A^[j*i] (0 : Z).val = 0 from
    (show IsFixedPt (⇑A) 0 from map_zero _).iterate (j*i),dist_comm]
  exact hq' hsmall

end OneSided.TorusLine

