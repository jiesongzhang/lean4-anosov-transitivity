module

public import OneSided.Canonical
public import OneSided.LeafRadial

/-!
# Unbounded intrinsic radii from pointwise nontriviality

A stable partner for x also gives stable partners for nearby points.
Intersecting at a sufficiently late time and then pulling back controls
how far the partner moves. The radius for this intersection is chosen
before the time, using two-sided shadowing at an arbitrary accuracy.
-/

@[expose] public section

open Set Metric Function Filter Topology
namespace OneSided.PathAtlas

variable {M : Type} [MetricSpace M] {g : M ≃ₜ M} (A : PathAtlas g)

include A in
/-- Every neighborhood of a stable partner meets the stable sets
of all points in some neighborhood of the base point. -/
theorem nearby_partner (hs : Dynamics.HasTwoSidedShadowing g) {x y : M}
    (hy : Asymptotic g y x) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ z in 𝓝 x, ∃ w, Asymptotic g w z ∧ dist w y < r := by
  obtain ⟨ε,hε,hb⟩ := bracket_of_shadowing hs (lt_min A.radius_pos (half_pos hr))
  obtain ⟨n,hn⟩ := (hy.eventually_lt_const hε).exists
  have hnear : ∀ᶠ z in 𝓝 x, dist (g^[n] z) (g^[n] y) < ε :=
    (isOpen_ball.preimage (g.continuous.iterate n)).mem_nhds
      (mem_ball.mpr ((dist_comm _ _).trans_lt hn))
  filter_upwards [hnear] with z hz
  obtain ⟨w,hw,hu⟩ := hb _ _ hz
  refine ⟨g.symm^[n] w,?_,?_⟩
  · have core : w ∈ orbitCore g A.γ (g^[n] z) :=
      fun i => (hw i).trans (min_le_left _ _)
    obtain ⟨R,hR⟩ := A.core_bound
    have h : Reach g A.θ R (g^[n] z) (g^[n] (g.symm^[n] w)) := by
      rw [(show LeftInverse (⇑g) (⇑g.symm) from g.right_inv).iterate n]
      exact hR _ _ core
    exact A.asymptotic (h.pull_iterate A.nonneg h.nonneg A.H_ge A.product A.inverse)
  · have hd := hu n
    rw [(show LeftInverse (⇑g.symm) (⇑g) from g.left_inv).iterate n] at hd
    exact (hd.trans (min_le_right _ _)).trans_lt (half_lt_self hr)

variable [CompactSpace M]

include A in
/-- Compactness turns pointwise nontriviality into separation at a common scale. -/
theorem uniform_separation (hs : Dynamics.HasTwoSidedShadowing g)
    (h : ∀ x : M, ∃ y, Asymptotic g y x ∧ y ≠ x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x, ∃ y, Asymptotic g y x ∧ ε ≤ dist x y := by
  let U (r : Ioi (0 : ℝ)) := interior {x | ∃ y, Asymptotic g y x ∧ r.val ≤ dist x y}
  have mono : Antitone U := by
    intro a b hab
    apply interior_mono
    rintro x ⟨y,hy,hd⟩
    exact ⟨y,hy,le_trans (show a.val ≤ b.val from hab) hd⟩
  have dir : Directed (· ⊆ ·) U :=
    fun a b => ⟨min a b, mono (min_le_left _ _), mono (min_le_right _ _)⟩
  have cov : univ ⊆ ⋃ r, U r := by
    intro x _
    obtain ⟨y,hy,hne⟩ := h x
    have hp := dist_pos.mpr (Ne.symm hne)
    have hq : 0 < dist x y / 3 := by positivity
    refine mem_iUnion.mpr ⟨⟨_,hq⟩, mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [A.nearby_partner hs hy hq, ball_mem_nhds x hq] with z hz hzx
    obtain ⟨w,hw,hw'⟩ := hz
    refine ⟨w,hw,?_⟩
    have hdist := mem_ball.mp hzx
    rw [dist_comm] at hdist
    change dist x y / 3 ≤ dist z w
    linarith only [dist_triangle x z y, dist_triangle z w y, hdist, hw']
  obtain ⟨r,hr⟩ := isCompact_univ.elim_directed_cover U (fun _ => isOpen_interior) cov dir
  exact ⟨r.val,r.property,fun x => interior_subset (hr (mem_univ x))⟩

/-- Each nonnegative radius occurs on every stable leaf. Only pointwise
nontriviality of the global stable sets is needed besides the atlas and shadowing. -/
theorem radial_of_nontrivial (hs : Dynamics.HasTwoSidedShadowing g)
    (h : ∀ x : M, ∃ y, Asymptotic g y x ∧ y ≠ x)
    (x : M) (t : ℝ) (ht : 0 ≤ t) : ∃ y, Asymptotic g y x ∧ A.leafDist x y = t :=
  A.radial (A.uniform_separation hs h) x t ht

end OneSided.PathAtlas
