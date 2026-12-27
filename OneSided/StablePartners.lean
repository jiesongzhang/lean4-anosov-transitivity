module

public import OneSided.FixedScale
public import OneSided.SomePartner

/-!
# Stable leaves are either all trivial or all nontrivial

The points with a distinct stable partner form an open set by shadowing.
If the stable leaf through x is trivial, all points in a small ambient
ball about x belong to a single local unstable set. A short nonconstant
stable segment in that ball would violate expansivity.
-/

@[expose] public section

open Metric Filter Set Topology unitInterval
namespace OneSided.PathAtlas

variable {M : Type} [MetricSpace M] [CompactSpace M] {g : M ≃ₜ M} (A : PathAtlas g)

theorem small_partner {x y : M} (hy : Asymptotic g y x) (hne : y ≠ x)
    {r : ℝ} (hr : 0 < r) :
    ∃ w, w ∈ orbitCore g A.γ x ∧ dist w x < r ∧ w ≠ x := by
  let p := OrbitLeaf.center A x
  let q : OrbitLeaf A x := ⟨y,hy⟩
  have hq : 0 < dist p q := dist_pos.mpr fun e => hne (congrArg OrbitLeaf.pt e.symm)
  let t := min (min (r/2) (A.γ/2)) (dist p q)
  have ht : 0 < t := lt_min (lt_min (half_pos hr) (half_pos A.radius_pos)) hq
  obtain ⟨c,hc,hp,hq',_⟩ := OrbitLeaf.segments A x p q
  have hcont : Continuous (fun s => dist p (c s)) := continuous_const.dist hc
  have hb : t ∈ Icc (dist p (c 0)) (dist p (c 1)) := by
    rw [hp,hq',dist_self]
    exact ⟨ht.le,min_le_right _ _⟩
  obtain ⟨s,_,hs⟩ := isPreconnected_univ.intermediate_value (mem_univ (0 : I))
    (mem_univ (1 : I)) hcont.continuousOn hb
  change dist p (c s) = t at hs
  have hd : A.leafDist x (c s).pt = t := hs
  have hu : t ≤ min (r/2) (A.γ/2) := min_le_left _ _
  refine ⟨(c s).pt, A.leafBall_subset_core x A.γ ⟨(c s).stable, ?_⟩, ?_, ?_⟩
  · exact hd.trans_lt ((hu.trans (min_le_right _ _)).trans_lt (half_lt_self A.radius_pos))
  · rw [dist_comm]
    exact (p.ambient_le (c s)).trans_lt (hs.trans_lt
      ((hu.trans (min_le_left _ _)).trans_lt (half_lt_self hr)))
  · intro he
    have heq : c s = p := OrbitLeaf.ext he
    rw [heq,dist_self] at hs
    exact ht.ne hs

include A in
theorem partners_clopen (hs : Dynamics.HasTwoSidedShadowing g) :
    IsClopen {x : M | ∃ y, Asymptotic g y x ∧ y ≠ x} := by
  constructor
  · apply isOpen_compl_iff.mp
    apply Metric.isOpen_iff.mpr
    intro x hx
    obtain ⟨ε,hε,hb⟩ := bracket_of_shadowing hs (half_pos A.radius_pos)
    have inv (y : M) (hy : dist y x < ε) : x ∈ orbitCore g.symm (A.γ/2) y := by
      obtain ⟨w,hw,hu⟩ := hb x y ((dist_comm _ _).trans_lt hy)
      obtain ⟨R,hR⟩ := A.core_bound
      have he : w = x := by
        by_contra hne
        exact hx ⟨w,A.asymptotic (hR x w (fun n =>
          (hw n).trans (half_le_self A.radius_pos.le))),hne⟩
      exact he ▸ hu
    refine ⟨ε,hε,?_⟩
    rintro y hy ⟨z,hz,hne⟩
    have hxy := mem_ball.mp hy
    obtain ⟨w,hw,hd,hwne⟩ := A.small_partner hz hne (sub_pos.mpr hxy)
    have hw' := inv w ((dist_triangle w y x).trans_lt (by linarith only [hd]))
    have hy' := inv y hxy
    exact hwne (A.toOrbitRates.expansive.2 (by
      intro n
      cases n with
      | ofNat m =>
        rw [Int.ofNat_eq_natCast, Dynamics.homeomorph_zpow_natCast_eq_iterate,
          Dynamics.homeomorph_zpow_natCast_eq_iterate]
        exact hw m
      | negSucc m =>
        rw [show Int.negSucc m = -((m + 1 : ℕ) : ℤ) from rfl,
          ← Dynamics.homeomorph_symm_zpow_apply, ← Dynamics.homeomorph_symm_zpow_apply,
          Dynamics.homeomorph_zpow_natCast_eq_iterate, Dynamics.homeomorph_zpow_natCast_eq_iterate]
        have h := hw' (m+1)
        rw [dist_comm] at h
        exact (dist_triangle _ (g.symm^[m+1] x) _).trans
          ((add_le_add h (hy' (m+1))).trans (add_halves A.γ).le)))
  · apply isOpen_iff_mem_nhds.mpr
    rintro x ⟨y,hy,hne⟩
    have hp := dist_pos.mpr hne
    filter_upwards [A.nearby_partner hs hy (half_pos hp), ball_mem_nhds x (half_pos hp)]
      with z hz hzx
    obtain ⟨w,hw,hd⟩ := hz
    refine ⟨w,hw,?_⟩
    rintro rfl
    rw [dist_comm] at hd
    exact (lt_irrefl _ ((dist_triangle y w x).trans_lt
      ((add_lt_add hd (mem_ball.mp hzx)).trans_eq (add_halves _))))

variable [ConnectedSpace M] [Nontrivial M] (U : PathAtlas g.symm)

include A U in
theorem partners (hs : Dynamics.HasTwoSidedShadowing g) :
    ∀ x, ∃ y, Asymptotic g y x ∧ y ≠ x := by
  obtain ⟨x,hx⟩ := A.exists_partner U hs
  have he := (A.partners_clopen hs).eq_univ ⟨x,hx⟩
  exact fun z => (show z ∈ {p | ∃ q, Asymptotic g q p ∧ q ≠ p} by rw [he]; exact mem_univ z)

/-- Every intrinsic radius occurs, without a leaf nontriviality assumption. -/
theorem full_radii (hb : FixedScale A.toOrbitRates U.toOrbitRates)
    (x : M) (t : ℝ) (ht : 0 ≤ t) : ∃ y, Asymptotic g y x ∧ A.leafDist x y = t :=
  A.radial_of_nontrivial hb.shadowing (A.partners U hb.shadowing) x t ht

end OneSided.PathAtlas
