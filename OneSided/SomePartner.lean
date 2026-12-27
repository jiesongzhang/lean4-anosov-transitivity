module

public import OneSided.IntrinsicBoxes

/-!
# At least one nontrivial stable leaf

If every stable leaf were a singleton, the local products would make each
unstable leaf open and its intrinsic distance continuous in the ambient
topology. Connectedness would leave only one unstable leaf. Compactness
would then bound its radius, contradicting intrinsic radial realization.
-/

@[expose] public section

open Set Metric
namespace OneSided.PathAtlas

variable {M : Type} [MetricSpace M] [CompactSpace M] [ConnectedSpace M] [Nontrivial M]
    {g : M ≃ₜ M} (A : PathAtlas g) (U : PathAtlas g.symm)

include A U in
/-- Some pair of distinct points is forward asymptotic. -/
theorem exists_partner (hs : Dynamics.HasTwoSidedShadowing g) :
    ∃ x y, Asymptotic g y x ∧ y ≠ x := by
  by_contra! h
  have hnear (r : ℝ) (hr : 0 < r) : ∃ δ : ℝ, 0 < δ ∧ ∀ y z, dist z y < δ →
      Asymptotic g.symm z y ∧ U.leafDist y z < r := by
    obtain ⟨δ, hδ, hB⟩ := A.small_intersections U hs zero_lt_one hr
    refine ⟨δ, hδ, ?_⟩
    intro y z hzy
    obtain ⟨w, hw, hu⟩ := hB z y hzy
    rwa [← h z w hw.1]
  have hall (x y : M) : Asymptotic g.symm y x := by
    let S := {z | Asymptotic g.symm z x}
    obtain ⟨δ, hδ, hb⟩ := hnear 1 zero_lt_one
    have hc : IsClopen S := by
      constructor
      · apply isOpen_compl_iff.mp
        refine Metric.isOpen_iff.mpr fun z hz => ⟨δ, hδ, ?_⟩
        intro w hw hmem
        exact hz (U.trans hmem (hb w z ((dist_comm z w).trans_lt (mem_ball.mp hw))).1)
      · refine Metric.isOpen_iff.mpr fun z hz => ⟨δ, hδ, ?_⟩
        intro w hw
        exact U.trans hz (hb z w (mem_ball.mp hw)).1
    have hfull := hc.eq_univ ⟨x, (hb x x (by rwa [dist_self])).1⟩
    change y ∈ S
    rw [hfull]
    exact mem_univ _
  have partners (y : M) : ∃ z, Asymptotic g.symm z y ∧ z ≠ y := by
    obtain ⟨z, hz⟩ := exists_ne y
    exact ⟨z, hall y z, hz⟩
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  have hc : Continuous (U.leafDist x) := by
    apply Metric.continuous_iff.mpr
    intro y r hr
    obtain ⟨δ, hδ, hb⟩ := hnear r hr
    refine ⟨δ, hδ, ?_⟩
    intro z hz
    rw [Real.dist_eq]
    exact (U.triangle x y z (hall x y) (hall y z)).trans_lt (hb y z hz).2
  obtain ⟨p, _, hm⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
  have hp := dist_nonneg.trans (U.ambient_dist x p (hall x p))
  obtain ⟨q, _, hq⟩ := U.radial_of_nontrivial hs.symm partners x (U.leafDist x p + 1)
    (by positivity)
  exact (lt_add_one _).not_ge (hq.ge.trans (hm (mem_univ q)))

end OneSided.PathAtlas
