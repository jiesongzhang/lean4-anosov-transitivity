module

public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.UniformSpace.Compact
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Finite choices of tangent charts

Using the chart at a prescribed point on a whole neighborhood lets us
read uniform estimates in the desired trivialization. At chart switches,
only finitely many coordinate changes need to be controlled.
-/

@[expose] public section
open Filter Function Set Topology Metric
namespace OneSided.BundleHolder

theorem finite_envelope {X ι : Type*} {l : Filter X} (s : Set ι) (hs : s.Finite)
    (P : ι → X → ℝ → Prop) (hm : ∀ i x, Monotone (P i x))
    (h : ∀ i ∈ s, ∃ K : ℝ, ∀ᶠ x in l, P i x K) :
    ∃ K : ℝ, ∀ᶠ x in l, ∀ i ∈ s, P i x K := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i s _ _ ih =>
    obtain ⟨A,ha⟩ := h i (mem_insert _ _)
    obtain ⟨B,hb⟩ := ih (fun j hj => h j (mem_insert_of_mem _ hj))
    refine ⟨max A B,?_⟩
    filter_upwards [ha,hb] with x hx hy j hj
    rcases hj with rfl|hj
    · exact hm j x (le_max_left _ _) hx
    · exact hm j x (le_max_right _ _) (hy j hj)

variable {X : Type*} [MetricSpace X]

theorem diagonal_bound [CompactSpace X] (P : X → X → ℝ → Prop)
    (hm : ∀ x y, Monotone (P x y))
    (h : ∀ p, ∃ K : ℝ, ∀ᶠ t : X × X in 𝓝 (p,p), P t.1 t.2 K) :
    ∃ K δ : ℝ, 1 ≤ K ∧ 0 < δ ∧
      ∀ x y, dist x y < δ → P x y K := by
  let V (K : ℝ) := interior {t : X × X | P t.1 t.2 K}
  have hV : Monotone V := fun _ _ e => interior_mono fun t ht => hm t.1 t.2 e ht
  have hu : diagonal X ⊆ ⋃ K, V K := by
    rintro ⟨x,y⟩ (e : x = y)
    subst y
    obtain ⟨K,hK⟩ := h x
    exact mem_iUnion.mpr ⟨K,mem_interior_iff_mem_nhds.mpr hK⟩
  obtain ⟨K,hK⟩ := isCompact_diagonal.elim_directed_cover V (fun _ => isOpen_interior)
    hu hV.directed_le
  have hn : V K ∈ uniformity X := by
    rw [← nhdsSet_diagonal_eq_uniformity]
    exact isOpen_interior.mem_nhdsSet.mpr hK
  obtain ⟨δ,hδ,hd⟩ := uniformity_basis_dist.mem_iff.mp hn
  exact ⟨max 1 K,δ,le_max_left _ _,hδ,fun x y hxy => hm _ _ (le_max_right _ _)
    (interior_subset (hd (show (x,y) ∈ _ from hxy)))⟩


structure LocalChoice (U : X → Set X) where
  c : X → X
  finite : (range c).Finite
  good : ∀ a, closure (c ⁻¹' {a}) ⊆ U a

namespace LocalChoice
variable {U : X → Set X}

theorem centered [CompactSpace X] (h : ∀ p, U p ∈ 𝓝 p) (p : X) :
    ∃ c : LocalChoice U, ∀ᶠ y in 𝓝 p, c.c y = p := by
  classical
  choose r hr hu using fun x => Metric.nhds_basis_closedBall.mem_iff.mp (h x)
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun x => ball x (r x))
    (fun _ => isOpen_ball) (fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self (hr x)⟩)
  choose a ha hball using fun x => mem_iUnion₂.mp (hs (mem_univ x))
  let c (x) := if x ∈ ball p (r p) then p else a x
  have hc (x) : c x ∈ insert p (s : Set X) ∧ x ∈ ball (c x) (r (c x)) := by
    unfold c
    split
    · exact ⟨mem_insert _ _,by assumption⟩
    · exact ⟨mem_insert_of_mem _ (ha x),hball x⟩
  have hf : (range c).Finite := (s.finite_toSet.insert p).subset
    (by rintro _ ⟨x,rfl⟩; exact (hc x).1)
  have hg (b : X) : closure (c ⁻¹' {b}) ⊆ U b := by
    apply Subset.trans _ (hu b)
    apply closure_minimal _ isClosed_closedBall
    rintro y (hy : c y = b)
    rw [← hy]
    exact ball_subset_closedBall (hc y).2
  exact ⟨⟨c,hf,hg⟩,eventually_of_mem (ball_mem_nhds p (hr p)) (fun _ hy => ite_eq_left hy)⟩

theorem valid_near (C : LocalChoice U) (p : X) : ∀ᶠ y in 𝓝 p, p ∈ U (C.c y) := by
  have h : ∀ᶠ y in 𝓝 p, ∀ i ∈ range C.c, C.c y = i → p ∈ U i := by
    apply C.finite.eventually_all.mpr
    intro i _
    by_cases hp : p ∈ U i
    · exact Eventually.of_forall fun _ _ => hp
    have hn : (closure (C.c ⁻¹' {i}))ᶜ ∈ 𝓝 p :=
      isClosed_closure.isOpen_compl.mem_nhds (fun h => hp (C.good i h))
    exact eventually_of_mem hn fun _ hy he => (hy (subset_closure he)).elim
  exact h.mono fun y hy => hy _ (mem_range_self _) rfl


theorem uniform_pair [CompactSpace X] (C : LocalChoice U) {f : X → X} (hf : Continuous f)
    (P : X → X → X → X → ℝ → Prop) (hm : ∀ a b x y, Monotone (P a b x y))
    (h : ∀ p a b, p ∈ U a → f p ∈ U b →
      ∃ K : ℝ, ∀ᶠ t : X × X in 𝓝 (p,p), P a b t.1 t.2 K) :
    ∃ K δ : ℝ, 1 ≤ K ∧ 0 < δ ∧
      ∀ x y, dist x y < δ → P (C.c x) (C.c (f x)) x y K := by
  apply diagonal_bound _ (fun x y => hm _ _ x y)
  intro p
  let s := ((range C.c) ×ˢ (range C.c)) ∩ {i | p ∈ U i.1 ∧ f p ∈ U i.2}
  have hs : s.Finite := (C.finite.prod C.finite).inter_of_left _
  obtain ⟨K,hK⟩ := finite_envelope (l := 𝓝 (p,p)) s hs
    (fun i t => P i.1 i.2 t.1 t.2) (fun _ _ => hm _ _ _ _)
    (fun _ hi => h _ _ _ hi.2.1 hi.2.2)
  refine ⟨K,?_⟩
  filter_upwards [hK,(continuous_fst.tendsto (p,p)).eventually (C.valid_near p),
    ((hf.comp continuous_fst).tendsto (p,p)).eventually (C.valid_near (f p))] with t ht ha hb
  exact ht (C.c t.1,C.c (f t.1)) ⟨⟨mem_range_self _,mem_range_self _⟩,ha,hb⟩

end LocalChoice
end OneSided.BundleHolder
