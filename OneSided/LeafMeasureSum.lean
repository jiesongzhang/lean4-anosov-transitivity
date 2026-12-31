module

public import OneSided.BracketArea
public import Mathlib.Topology.Compactness.Lindelof

/-!
# The sum of the measures of the stable leaves

The stable partition is indexed by its quotient, so each stable class
contributes exactly once. The sum is allowed to be uncountable. Local
one-step estimates on individual leaves suffice for the global inverse
bound and forward preservation of null sets. The bracket estimate is
also checked on two individual leaves.
-/

@[expose] public section

open Set MeasureTheory Metric
open scoped ENNReal
namespace OneSided

variable {M : Type} [MetricSpace M] {g : M ≃ₜ M}

namespace PathAtlas

variable (A : PathAtlas g)

def stableRel : Setoid M where
  r x y := Asymptotic g x y
  iseqv := ⟨fun x => (OrbitLeaf.center A x).stable,
    fun {_ _} h => by
      obtain ⟨_,hr⟩ := A.finite h
      exact A.asymptotic hr.symm,fun {_ _ _} h h' => A.trans h' h⟩

/-- Unbased stable classes, used to index the leaf sum. -/
abbrev Leaf := Quotient A.stableRel

def leaf (x : M) : A.Leaf := Quotient.mk A.stableRel x

theorem leaf_eq {x y : M} : A.leaf x = A.leaf y ↔ Asymptotic g x y := Quotient.eq

def fiber (i : A.Leaf) : Set M := {x | A.leaf x = i}

variable [CompactSpace M]

/-- A change of variables on the index set, with no measurable
structure required on the quotient. -/
def leafPerm : Equiv.Perm A.Leaf :=
  Quotient.congr g.toEquiv fun x y => by
    change Asymptotic g x y ↔ Asymptotic g (g x) (g y)
    refine ⟨fun h => (A.leaf_contract _ _ h).1,fun h => ?_⟩
    simpa using (A.inverse_lip _ _ h).1

@[simp] theorem leafPerm_apply (x : M) : A.leafPerm (A.leaf x) = A.leaf (g x) := rfl

@[simp] theorem leafPerm_symm_apply (x : M) :
    A.leafPerm.symm (A.leaf x) = A.leaf (g.symm x) := rfl

theorem fiber_preimage (x : M) : g ⁻¹' A.fiber (A.leaf x) = A.fiber (A.leaf (g.symm x)) := by
  ext y
  change A.leafPerm (A.leaf y) = A.leaf x ↔ A.leaf y = A.leafPerm.symm (A.leaf x)
  exact A.leafPerm.eq_symm_apply.symm

theorem fiber_image (x : M) : g '' A.fiber (A.leaf x) = A.fiber (A.leaf (g x)) := by
  rw [g.image_eq_preimage_symm]
  ext y
  change A.leafPerm.symm (A.leaf y) = A.leaf x ↔ A.leaf y = A.leafPerm (A.leaf x)
  exact A.leafPerm.symm_apply_eq

/-- Even for a different positive radius at every point the intrinsic
disks admit a countable subcover along any given stable class. -/
theorem cover_fiber (x : M) {r : M → ℝ} (hr : ∀ y, 0 < r y) :
    ∃ c : ℕ → M, (∀ i, A.leaf (c i) = A.leaf x) ∧
      A.fiber (A.leaf x) ⊆ ⋃ i, A.disk (c i) (r (c i)) := by
  let : Nonempty (OrbitLeaf A x) := ⟨OrbitLeaf.center A x⟩
  obtain ⟨u,hu⟩ := isLindelof_univ.indexed_countable_subcover
    (fun z : OrbitLeaf A x => ball z (r z.pt)) (fun _ => isOpen_ball)
    (fun z _ => mem_iUnion.mpr ⟨z,mem_ball_self (hr _)⟩)
  refine ⟨fun i => (u i).pt,fun i => A.leaf_eq.mpr (u i).stable,fun y hy => ?_⟩
  let p : OrbitLeaf A x := ⟨y,A.leaf_eq.mp hy⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hu (mem_univ p))
  have h := (u i).reach_dist p
  exact mem_iUnion.mpr ⟨i,A.asymptotic h,(A.leafDist_le h).trans_lt
    ((dist_comm _ _).trans_lt (mem_ball.mp hi))⟩

variable [MeasurableSpace M] [BorelSpace M]

theorem measurable_fiber (i : A.Leaf) : MeasurableSet (A.fiber i) := by
  induction i using Quotient.inductionOn with
  | h x =>
    have he : A.fiber (A.leaf x) = ⋃ n : ℕ, A.disk x n := by
      ext y
      rw [mem_iUnion]
      refine ⟨fun h => ?_,fun ⟨_,hy⟩ => A.leaf_eq.mpr hy.1⟩
      obtain ⟨n,hn⟩ := exists_nat_gt (A.leafDist x y)
      exact ⟨n,A.leaf_eq.mp h,hn⟩
    rw [show Quotient.mk A.stableRel x = A.leaf x from rfl,he]
    exact MeasurableSet.iUnion fun _ => A.measurableSet_leafBall _ _

end PathAtlas

variable [MeasurableSpace M] {A : PathAtlas g} {U : PathAtlas g.symm}

/-- One measure for each stable class. Only its values within the class
are used. The one-step estimates are tested in a disk about each point
with a radius that can vary from point to point. -/
structure LeafVolumes (A : PathAtlas g) where
  ν : A.Leaf → Measure M
  finite : ∀ x, ∃ r : ℝ, 0 < r ∧ ν (A.leaf x) (A.disk x r) ≠ ∞
  positive : ∀ x r, 0 < r → ν (A.leaf x) (A.disk x r) ≠ 0
  H : ℝ
  H_ge : 1 ≤ H
  step : ∀ x, ∃ r : ℝ, 0 < r ∧ ∀ s ⊆ A.disk x r, MeasurableSet s →
    ν (A.leaf (g.symm x)) (g ⁻¹' s) ≤ ENNReal.ofReal H * ν (A.leaf x) s ∧
    (ν (A.leaf x) s = 0 → ν (A.leaf (g x)) (g '' s) = 0)

namespace LeafVolumes

variable (V : LeafVolumes A)

noncomputable def component (i : A.Leaf) : Measure M :=
  (V.ν i).restrict (A.fiber i)

noncomputable def total : Measure M := Measure.sum V.component

variable [CompactSpace M] [BorelSpace M]

/-- An arbitrary subset of one leaf has its original mass. No
measurability of the subset or countability of the partition is used. -/
theorem total_eq {i : A.Leaf} {s : Set M} (hs : s ⊆ A.fiber i) : V.total s = V.ν i s := by
  let t := toMeasurable (V.ν i) s ∩ A.fiber i
  have ht : MeasurableSet t := (measurableSet_toMeasurable _ _).inter (A.measurable_fiber _)
  apply le_antisymm
  · apply (measure_mono (μ := V.total) (show s ⊆ t from fun _ hz =>
      ⟨subset_toMeasurable _ _ hz,hs hz⟩)).trans
    rw [total,Measure.sum_apply _ ht,tsum_eq_single i]
    · exact (Measure.restrict_le_self t).trans ((measure_mono inter_subset_left).trans_eq
        (measure_toMeasurable _))
    intro j hji
    rw [component,Measure.restrict_apply ht]
    have he : t ∩ A.fiber j = ∅ := eq_empty_of_forall_notMem fun _ h =>
      hji (Eq.trans (Eq.symm h.2) h.1.2)
    rw [he,measure_empty]
  · rw [← Measure.restrict_eq_self (V.ν i) hs]
    exact Measure.le_sum V.component i s

theorem disk_eq (x : M) (r : ℝ) : V.total (A.disk x r) = V.ν (A.leaf x) (A.disk x r) :=
  V.total_eq fun _ hz => A.leaf_eq.mpr hz.1

/-- Pass from local one-step estimates to a whole stable leaf by
disjointifying in that leaf. -/
theorem step_on_leaf (x : M) {s : Set M} (hs : s ⊆ A.fiber (A.leaf x)) (hm : MeasurableSet s) :
    V.ν (A.leaf (g.symm x)) (g ⁻¹' s) ≤ ENNReal.ofReal V.H * V.ν (A.leaf x) s ∧
    (V.ν (A.leaf x) s = 0 → V.ν (A.leaf (g x)) (g '' s) = 0) := by
  choose r hr hstep using V.step
  obtain ⟨c,hc,hcov⟩ := A.cover_fiber x hr
  let T (i : ℕ) := s ∩ A.disk (c i) (r (c i))
  let W := disjointed T
  have hw : (⋃ i, W i) = s := by
    rw [show W = disjointed T from rfl,iUnion_disjointed]
    exact iUnion_subset (fun _ => inter_subset_left) |>.antisymm
      (fun _ hz => let ⟨i,hi⟩ := mem_iUnion.mp (hcov (hs hz)); mem_iUnion.mpr ⟨i,hz,hi⟩)
  have hmW : ∀ i, MeasurableSet (W i) :=
    MeasurableSet.disjointed fun i => hm.inter (A.measurableSet_leafBall _ _)
  have hb (i : ℕ) : V.ν (A.leaf (g.symm x)) (g ⁻¹' W i) ≤
        ENNReal.ofReal V.H * V.ν (A.leaf x) (W i) ∧
      (V.ν (A.leaf x) (W i) = 0 → V.ν (A.leaf (g x)) (g '' W i) = 0) := by
    have h := hstep (c i) (W i) ((disjointed_subset T i).trans inter_subset_right) (hmW i)
    rwa [← A.leafPerm_symm_apply,← A.leafPerm_apply,hc i,A.leafPerm_apply,
      A.leafPerm_symm_apply] at h
  constructor
  · rw [← hw,preimage_iUnion,measure_iUnion (disjoint_disjointed T) hmW,← ENNReal.tsum_mul_left]
    exact (measure_iUnion_le _).trans (tsum_le_tsum fun i => (hb i).1)
  · intro h
    rw [← hw,image_iUnion]
    exact measure_iUnion_null fun i => (hb i).2
      (measure_mono_null ((disjointed_subset T i).trans inter_subset_left) h)

theorem component_step (i : A.Leaf) (s : Set M) :
    MeasurableSet s →
    V.component (A.leafPerm.symm i) (g ⁻¹' s) ≤ ENNReal.ofReal V.H * V.component i s ∧
    (V.component i s = 0 → V.component (A.leafPerm i) (g '' s) = 0) := by
  intro hm
  induction i using Quotient.inductionOn with
  | h x =>
    have h := V.step_on_leaf x inter_subset_right (hm.inter (A.measurable_fiber _))
    rw [preimage_inter,A.fiber_preimage,image_inter g.injective,A.fiber_image] at h
    simp only [component,Measure.restrict_apply' (A.measurable_fiber _)]
    exact h

/-- Summing the single-leaf inequalities only requires a permutation of
the stable classes. -/
noncomputable def diskMeasure : DiskMeasure A V.total where
  finite := fun x => by
    obtain ⟨r,hr,h⟩ := V.finite x
    exact ⟨r,hr,by rwa [V.disk_eq]⟩
  positive := fun x r hr => by rw [V.disk_eq]; exact V.positive x r hr
  H := V.H
  H_ge := V.H_ge
  bound := by
    intro s hm
    rw [total,Measure.sum_apply _ (hm.preimage g.continuous.measurable),Measure.sum_apply _ hm,
      ← ENNReal.tsum_mul_left,← A.leafPerm.symm.tsum_eq (fun i => V.component i (g ⁻¹' s))]
    exact tsum_le_tsum fun i => (V.component_step i s hm).1
  push_null := by
    intro s hm hz
    have him : MeasurableSet (g '' s) := by
      rw [g.image_eq_preimage_symm]
      exact hm.preimage g.symm.continuous.measurable
    rw [total,Measure.sum_apply _ him,← A.leafPerm.tsum_eq (fun i => V.component i (g '' s)),
      tsum_eq_zero_iff]
    exact fun i => (V.component_step i s hm).2
      (nonpos_iff_eq_zero.mp ((Measure.le_sum _ i s).trans_eq hz))

/-- The scalar local area hypothesis can be verified using only the
measures of the source and target leaves, before forming the sum. -/
theorem areaBound (B : LocalRectangle A U)
    (h : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x y (s : Set M), MeasurableSet s →
      s ⊆ A.disk x B.r → (∀ z ∈ s, dist y z ≤ B.ε) →
      (∀ z ∈ s, B.meet y z ∈ U.disk z δ) →
      V.ν (A.leaf y) (B.meet y '' s) ≤ ENNReal.ofReal (1 + ε) * V.ν (A.leaf x) s) :
    B.AreaBound V.total := by
  intro ε hε
  obtain ⟨δ,hδ,hb⟩ := h ε hε
  refine ⟨δ,hδ,fun x y s hm hs hnear hshort => ?_⟩
  have ht : B.meet y '' s ⊆ A.fiber (A.leaf y) := by
    rintro _ ⟨z,hz,rfl⟩
    exact A.leaf_eq.mpr (A.asymptotic (B.spec _ _ (hnear z hz)).1)
  rw [V.total_eq ht,V.total_eq (i := A.leaf x) (fun _ hz => A.leaf_eq.mpr (hs hz).1)]
  exact hb x y s hm hs hnear hshort

end LeafVolumes
end OneSided
