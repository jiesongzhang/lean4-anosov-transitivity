module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Compactness.Compact

/-!
# A compact parameter space for local choices

Keep the local choice as part of the parameter. Different patches
may carry unrelated data even though they project to the same point.
The finite index is locally constant.
-/

@[expose] public section
open Function Filter Set Topology
namespace OneSided.LocalAddition

variable {M D : Type} [MetricSpace M]

theorem compact_choice [CompactSpace M] (P : M → D → Prop)
    (h : ∀ x, ∃ d, ∀ᶠ y in 𝓝 x, P y d) :
    ∃ (T : Type) (_ : MetricSpace T) (_ : CompactSpace T)
      (π : T → M) (d : T → D),
      Continuous π ∧ Surjective π ∧ (∀ t, ∀ᶠ u in 𝓝 t, d u = d t) ∧
        ∀ t, P (π t) (d t) := by
  classical
  choose d hd using h
  choose K hK closed sub using fun x =>
    exists_mem_nhds_isClosed_subset (show {y | P y (d x)} ∈ 𝓝 x from hd x)
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun x => interior (K x))
    (fun _ => isOpen_interior)
    (fun y _ => mem_iUnion.mpr ⟨y,mem_interior_iff_mem_nhds.mpr (hK y)⟩)
  have hev (i : s) : ∀ᶠ j in 𝓝 i, j = i := by simp [nhds_discrete]
  let B : Set (s × M) := {t | t.2 ∈ K t.1.val}
  have hB : IsClosed B := by
    apply isClosed_iff_clusterPt.mpr
    intro t ht
    have hi : ∀ᶠ u in 𝓝 t, (u : s × M).1 = t.1 :=
      (continuous_fst.tendsto t).eventually (hev _)
    let _ : (𝓝[B] t).NeBot := ht
    apply (closed _).mem_of_tendsto (continuous_snd.continuousAt.continuousWithinAt
      (s := B) (x := t))
    filter_upwards [self_mem_nhdsWithin,hi.filter_mono nhdsWithin_le_nhds] with u hu hui
    rw [← hui]
    exact hu
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp hB.isCompact
  refine ⟨B, inferInstance, inferInstance, (fun t => t.val.2), (fun t => d t.val.1.val),
    continuous_snd.comp continuous_subtype_val, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨x,hx,hy⟩ := mem_iUnion₂.mp (hs (mem_univ y))
    exact ⟨⟨(⟨x,hx⟩,y),show y ∈ K x from interior_subset hy⟩,rfl⟩
  · intro t
    filter_upwards [((continuous_fst.comp continuous_subtype_val).tendsto t).eventually
      (hev _)] with u hu
    exact congrArg (fun i : s => d i.val) hu
  · exact fun t => sub _ t.property

end OneSided.LocalAddition
