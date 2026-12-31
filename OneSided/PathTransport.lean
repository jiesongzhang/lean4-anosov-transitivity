module

public import OneSided.ProductCoverGraphs
public import OneSided.ProductCoverTotal
public import OneSided.LeafVariation

/-!
# Transport over an entire rectifiable unstable path

The estimate below is simultaneous in the point on the disk and the
time along the path. Path length is measured in the ambient manifold.
The product projection moves the whole disk continuously, so paths with
the same endpoint induce the same transport.
-/

@[expose] public section
open Set Function Metric Topology
open scoped unitInterval
namespace OneSided.ProductCover

variable {M : Type} [MetricSpace M] [CompactSpace M] {g : M ≃ₜ M}
    {A : PathAtlas g} {U : PathAtlas g.symm} {r : ℝ} {x : M}
    (h : Continuation A U)

theorem Continuation.center_horizontal (v : OrbitLeaf U x) :
    h.horizontal v (OrbitLeaf.center A x) = OrbitLeaf.center A v.pt :=
  OrbitLeaf.ext (h.project_center v)

theorem Continuation.disk_estimate (Q : Quantitative A U r) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ {x : M} (v : OrbitLeaf U x)
      (z : OrbitLeaf A x), dist z (OrbitLeaf.center A x) ≤ r →
        dist (h.horizontal v z) (OrbitLeaf.center A v.pt) ≤
          K * (1 + dist (OrbitLeaf.center U x) v) ^ ε := by
  obtain ⟨K,hK,H⟩ := Q.moves hε
  refine ⟨K,hK,?_⟩
  intro x v z hz
  let p := OrbitLeaf.center A x
  have hb := H (Move.through h p v) p z ((dist_comm z p).symm.trans_le hz)
  rw [Move.through_pt h p v] at hb
  rw [dist_comm, ← h.center_horizontal v]
  exact hb

theorem Continuation.path_estimate (Q : Quantitative A U r) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ {x : M} (β : I → OrbitLeaf U x), Continuous β →
      β 0 = OrbitLeaf.center U x → BoundedVariationOn (OrbitLeaf.pt ∘ β) univ →
      ∀ t : I, ∀ z ∈ closedBall (OrbitLeaf.center A x) r,
        dist (h.horizontal (β t) z) (OrbitLeaf.center A (β t).pt) ≤
          K * (1 + (eVariationOn (OrbitLeaf.pt ∘ β) univ).toReal) ^ ε := by
  obtain ⟨K,hK,H⟩ := h.disk_estimate Q hε
  refine ⟨K,hK,?_⟩
  intro x β hc h0 hfin t z hz
  have hle : edist (β 0) (β t) ≤ eVariationOn (OrbitLeaf.pt ∘ β) univ :=
    (OrbitLeaf.edist_le_variation_Icc β hc (unitInterval.nonneg t)).trans
      (eVariationOn.mono _ (subset_univ _))
  rw [h0, edist_dist, ENNReal.ofReal_le_iff_le_toReal hfin] at hle
  apply (H (β t) z (mem_closedBall.mp hz)).trans
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) (add_le_add_right hle _) hε.le) hK.le

theorem Continuation.path_transport (B : LocalRectangle A U)
    (β : I → OrbitLeaf U x) (hc : Continuous β)
    (h0 : β 0 = OrbitLeaf.center U x) :
    Continuous (fun v : I × OrbitLeaf A x ↦ (h.horizontal (β v.1) v.2).pt) ∧
    (∀ z, (h.horizontal (β 0) z).pt = z.pt) ∧
    (∀ t, (h.horizontal (β t) (OrbitLeaf.center A x)).pt = (β t).pt) ∧
    (∀ z, ∃ γ : I → OrbitLeaf U z.pt, Continuous γ ∧
      ∀ t, (γ t).pt = (h.horizontal (β t) z).pt) := by
  refine ⟨(h.continuous_project B x).comp (continuous_snd.prodMk (hc.comp continuous_fst)),
    fun z ↦ ?_, fun t ↦ h.project_center (β t), fun z ↦ ?_⟩
  · rw [h0]
    exact h.project_base z
  · exact ⟨h.upright B z ∘ β, (h.upright B z).continuous.comp hc, fun _ ↦ rfl⟩

end OneSided.ProductCover
