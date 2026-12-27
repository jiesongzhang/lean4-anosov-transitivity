module

public import OneSided.CoreArcs
public import OneSided.GraphArc

/-!
# Uniform local arcs from Lipschitz graph charts

The product model and its chart may depend on the center, including the
dimensions of the factors. Only two local estimates must hold on neighborhoods
of centers. Nearby points of the orbit core lift into the chart, and the
product of the chart and inverse Lipschitz bounds is locally bounded.
Compactness yields a common radius and a single speed bound for all cores.
-/

@[expose] public section

open SmoothDynamics.StableGraph Set Metric unitInterval Filter Topology
open scoped NNReal

namespace OneSided

variable {M : Type} [MetricSpace M] {g : M ≃ₜ M} {γ δ C : ℝ} {x : M}

/-- A patch of a cross-contracting graph parametrizes part of the orbit
core. The inverse chart bound is only measured from its center. -/
structure GraphBox (g : M ≃ₜ M) (γ : ℝ) (x : M) (δ C : ℝ) where
  S : Type
  U : Type
  [normed : NormedAddCommGroup S]
  [linear : NormedSpace ℝ S]
  [complete : CompleteSpace S]
  [metric : MetricSpace U]
  [vertical : CompleteSpace U]
  F : S × U → S × U
  q : ℝ≥0
  cross : IsCrossContracting F q
  z : S × U
  bounded : z ∈ boundedSet F
  r : ℝ
  φ : S × U → M
  center : φ z = x
  core : MapsTo φ (boundedSet F ∩ ball z r) (orbitCore g γ x)
  A : ℝ≥0
  B : ℝ≥0
  chart : LipschitzOnWith A φ (ball z r)
  bound : (A : ℝ) * (B : ℝ) ≤ C
  lift : ∀ y ∈ orbitCore g γ x, dist x y < δ →
    ∃ w ∈ boundedSet F ∩ ball z r, φ w = y ∧ dist z w ≤ (B : ℝ) * dist x y

attribute [instance] GraphBox.normed GraphBox.linear GraphBox.complete GraphBox.metric
  GraphBox.vertical

/-- For centers in some neighborhood of each point, the chart radii and
distortion bounds can be chosen uniformly. -/
def LocalGraphBoxes (g : M ≃ₜ M) (γ : ℝ) : Prop :=
  ∀ p : M, ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ᶠ x in 𝓝 p, Nonempty (GraphBox g γ x δ C)

/-- Lift a second point, interpolate on the stable graph, and return by the chart. -/
theorem GraphBox.arc (b : GraphBox g γ x δ C) {y : M}
    (hy : y ∈ orbitCore g γ x) (hd : dist x y < δ) :
    ∃ c : I → M, c 0 = x ∧ c 1 = y ∧ (∀ t, c t ∈ orbitCore g γ x) ∧
      ∀ s t, dist (c s) (c t) ≤ C * dist x y * dist s t := by
  obtain ⟨w,⟨hw,hw'⟩,he,hb⟩ := b.lift y hy hd
  have hr : dist b.z w < b.r := (dist_comm _ _).trans_lt (mem_ball.mp hw')
  obtain ⟨c,h₀,h₁,him,hc⟩ := graph_arc_image b.cross b.bounded hw hr b.chart
  refine ⟨c,h₀.trans b.center,h₁.trans he,fun t => b.core.image_subset (him t),fun s t => ?_⟩
  apply (hc s t).trans
  apply mul_le_mul_of_nonneg_right _ dist_nonneg
  apply (mul_le_mul_of_nonneg_left hb b.A.coe_nonneg).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right b.bound dist_nonneg

/-- Compactness makes a local family of graph charts sufficient for uniform
arcs. The proof only takes smaller radii and larger speed constants. -/
theorem coreArcs_of_local_graphs [CompactSpace M] (h : LocalGraphBoxes g γ) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ CoreArcs g γ δ C := by
  let ι := {r : ℝ × ℝ // 0 < r.1 ∧ 0 < r.2}
  have : Nonempty ι := ⟨⟨(1,1),zero_lt_one,zero_lt_one⟩⟩
  let V (r : ι) := {x : M | ∀ y ∈ orbitCore g γ x, dist x y < r.val.1 →
    ∃ c : I → M, c 0 = x ∧ c 1 = y ∧ (∀ t, c t ∈ orbitCore g γ x) ∧
      ∀ s t, dist (c s) (c t) ≤ r.val.2 * dist x y * dist s t}
  have mono (r t : ι) (h₁ : t.val.1 ≤ r.val.1) (h₂ : r.val.2 ≤ t.val.2) :
      interior (V r) ⊆ interior (V t) := by
    apply interior_mono
    intro x hx y hy hd
    obtain ⟨c,h₀,h₁',hcore,hc⟩ := hx y hy (hd.trans_le h₁)
    refine ⟨c,h₀,h₁',hcore,fun a b => (hc a b).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ dist_nonneg) dist_nonneg
  have dir : Directed (· ⊆ ·) (fun r : ι => interior (V r)) := by
    intro r t
    refine ⟨⟨(min r.val.1 t.val.1, max r.val.2 t.val.2),
      lt_min r.property.1 t.property.1,r.property.2.trans_le (le_max_left _ _)⟩,
      mono _ _ (min_le_left _ _) (le_max_left _ _),
      mono _ _ (min_le_right _ _) (le_max_right _ _)⟩
  have cover : univ ⊆ ⋃ r : ι, interior (V r) := by
    intro p _
    obtain ⟨δ,C,hδ,hC,hp⟩ := h p
    refine mem_iUnion.mpr ⟨⟨(δ,C),hδ,hC⟩,mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [hp] with x hx
    obtain ⟨b⟩ := hx
    exact fun _ hy hd => b.arc hy hd
  obtain ⟨r,hr⟩ := isCompact_univ.elim_directed_cover (fun r : ι => interior (V r))
    (fun _ => isOpen_interior) cover dir
  exact ⟨r.val.1, r.val.2, r.property.1, r.property.2,
    fun x => interior_subset (hr (mem_univ x))⟩

end OneSided
