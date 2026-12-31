module

public import OneSided.SlideTrace

/-!
# A single slide on a stable disk

At the selected backward time, short ambient tracks stay in the local
unstable core. The analytic argument can therefore be posed on a single
map of disks. No choice of a center path occurs in the hypotheses for
that map.
-/

@[expose] public section

open Function Metric Set
namespace OneSided

variable {M : Type} [MetricSpace M] [CompactSpace M] {g : M ≃ₜ M}
  {A : PathAtlas g} {U : PathAtlas g.symm} {y p v : M} {r T ε : ℝ} {j : ℕ}

/-- A lift of a continuous ambient map into a bounded part of one
intrinsic leaf is continuous in the intrinsic topology. -/
theorem OrbitLeaf.continuousOn_of_bounded {X : Type*} [TopologicalSpace X]
    {s : Set X} {f : X → OrbitLeaf A v} {L : ℝ}
    (hf : ContinuousOn (fun x => (f x).pt) s)
    (hb : ∀ x ∈ s, dist (f x) (OrbitLeaf.center A v) ≤ L) : ContinuousOn f s := by
  let K := closedBall (OrbitLeaf.center A v) L
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let a (x : s) : K := ⟨f x, mem_closedBall.mpr (hb x x.property)⟩
  have hc : Continuous a := by
    apply continuous_of_isClosed_graph
    have he : a.graph = {q : s × K | (f q.1.val).pt = q.2.val.pt} := by
      ext q
      change a q.1 = q.2 ↔ _
      exact ⟨fun h => congrArg (fun z : K => z.val.pt) h,
        fun h => Subtype.ext (OrbitLeaf.ext h)⟩
    rw [he]
    exact isClosed_eq ((continuousOn_iff_continuous_domRestrict.mp hf).comp continuous_fst)
      (OrbitLeaf.continuous_pt.comp (continuous_subtype_val.comp continuous_snd))
  exact continuousOn_iff_continuous_domRestrict.mpr (continuous_subtype_val.comp hc)

/-- The short unstable legs are measured after pulling both endpoints
back by j steps. The map F is given at time zero. -/
structure DiskMap (A : PathAtlas g) (U : PathAtlas g.symm) {y v : M}
    (r : ℝ) (j : ℕ) (ε : ℝ) (F : OrbitLeaf A y → OrbitLeaf A v) : Prop where
  center : F (OrbitLeaf.center A y) = OrbitLeaf.center A v
  continuous : ContinuousOn F (closedBall (OrbitLeaf.center A y) r)
  legs : ∀ z ∈ closedBall (OrbitLeaf.center A y) r,
    Reach g.symm U.θ ε (g.symm^[j] z.pt) (g.symm^[j] (F z).pt)

namespace SlidePrefix

variable {β : ℝ → M} {h : SlideMap A y β}

theorem continuous_slice (Q : SlidePrefix A U y β r T h) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContinuousOn (h t) (closedBall (OrbitLeaf.center A y) r) := by
  obtain ⟨L,hL⟩ := Q.stable
  exact OrbitLeaf.continuousOn_of_bounded (Q.at_time ht) (hL t ht)

/-- Shortness of the entire track rules out a return on a different
unstable sheet. Its endpoint has small intrinsic unstable distance. -/
theorem pullback_core (Q : SlidePrefix A U y β r T h)
    {z : OrbitLeaf A y} (hz : z ∈ closedBall (OrbitLeaf.center A y) r)
    {η : ℝ} (hη : η ≤ U.γ)
    (hs : ∀ t ∈ Icc 0 T, dist (g.symm^[j] z.pt) (g.symm^[j] (h t z).pt) < η)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    g.symm^[j] (h t z).pt ∈ orbitCore g.symm η (g.symm^[j] z.pt) := by
  let f (u : ℝ) := g.symm^[j] (h u z).pt
  have h₀ : f 0 = g.symm^[j] z.pt := congrArg (g.symm^[j]) (Q.origin _ hz)
  have hf : ContinuousOn f (Icc 0 T) :=
    (g.symm.continuous.iterate j).comp_continuousOn (Q.track hz)
  have hd (u : ℝ) (hu : u ∈ Icc 0 T) : dist (f u) (f 0) ≤ η := by
    rw [h₀, dist_comm]
    exact (hs u hu).le
  obtain ⟨K,hK⟩ := Q.unstable
  have hb (u : ℝ) (hu : u ∈ Icc 0 T) : Reach g.symm U.θ K (f 0) (f u) := by
    rw [h₀]
    exact U.push_le j (hK u hu z hz)
  have hc := U.core_of_preconnected isPreconnected_Icc hf
    (left_mem_Icc.mpr (ht.1.trans ht.2)) (fun u hu => (hd u hu).trans hη) hb t ht
  rw [← h₀]
  intro n
  exact (U.contract _ _ _ hc (U.core_center _) n).trans
    ((mul_le_of_le_one_left dist_nonneg (pow_le_one₀ U.nonneg U.lt.le)).trans (hd t ht))

theorem diskMap (Q : SlidePrefix A U y β r T h)
    {η : ℝ} (hη : η ≤ U.γ) (hδ : η ≤ U.δ) (hε : U.C * η ≤ ε)
    (hs : ∀ t ∈ Icc 0 T, ∀ z ∈ closedBall (OrbitLeaf.center A y) r,
      dist (g.symm^[j] z.pt) (g.symm^[j] (h t z).pt) < η)
    {t : ℝ} (ht : t ∈ Icc 0 T) : DiskMap A U r j ε (h t) := by
  refine ⟨Q.center _ ht,Q.continuous_slice ht,fun z hz => ?_⟩
  have hc := Q.pullback_core hz hη (fun s h => hs s h z hz) ht
  exact (U.short (fun n => (hc n).trans hη) ((hs t ht z hz).trans_le hδ)).mono U.nonneg
    ((mul_le_mul_of_nonneg_left (hs t ht z hz).le U.C_pos.le).trans hε)

end SlidePrefix
end OneSided
