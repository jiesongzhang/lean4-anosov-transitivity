module

public import OneSided.LeafExtent

/-!
# Local products of intrinsic leaf balls

The core arc bound converts a shadowing accuracy to a pair of prescribed
intrinsic radii. Applying this at fixed radii gives the local boxes used
in the backward volume argument.
-/

@[expose] public section

open Set Metric Function Filter Topology
namespace OneSided

/-- Forward contraction on orbit cores alone implies two-sided expansivity.
Pulling a pair back arbitrarily far puts both points in the same core. -/
theorem OrbitRates.expansive {M : Type} [MetricSpace M] {g : M ≃ₜ M} (R : OrbitRates g) :
    Dynamics.IsTwoSidedExpansiveWith R.γ g := by
  refine ⟨R.radius_pos, ?_⟩
  intro x y h
  by_contra hxy
  have ht : Tendsto (fun n : ℕ => R.θ ^ n * R.γ) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one R.nonneg R.lt).mul_const R.γ
  obtain ⟨n, hn⟩ := (ht.eventually_lt_const (dist_pos.mpr hxy)).exists
  have hc : (g ^ (-(n : ℤ))) x ∈ orbitCore g R.γ ((g ^ (-(n : ℤ))) y) := by
    intro k
    simpa only [Dynamics.homeomorph_zpow_add_apply,
      Dynamics.homeomorph_zpow_natCast_eq_iterate] using h (k + -(n : ℤ))
  have hctr := R.contract _ _ _ hc (fun _ => by rw [dist_self]; exact R.radius_pos.le) n
  have hid (p : M) : g^[n] ((g ^ (-(n : ℤ))) p) = p := by
    rw [← Dynamics.homeomorph_zpow_natCast_eq_iterate, ← Dynamics.homeomorph_zpow_add_apply,
      add_neg_cancel, zpow_zero, Homeomorph.one_apply]
  rw [hid, hid] at hctr
  exact hn.not_ge (hctr.trans (mul_le_mul_of_nonneg_left (h _) (pow_nonneg R.nonneg n)))

namespace PathAtlas

variable {M : Type} [MetricSpace M] [CompactSpace M] {g : M ≃ₜ M}
  (A : PathAtlas g) (U : PathAtlas g.symm)

/-- A uniformly small orbit core fits in a prescribed intrinsic ball. -/
theorem core_subset_leafBall {r : ℝ} (hr : 0 < r) :
    ∃ a : ℝ, 0 < a ∧ ∀ x, orbitCore g a x ⊆
      leafBall (fun x y => Asymptotic g y x) A.leafDist x r := by
  let b := min A.γ (min A.δ (r / A.C))
  have hb : 0 < b := lt_min A.radius_pos (lt_min A.small_pos (div_pos hr A.C_pos))
  refine ⟨b / 2, half_pos hb, ?_⟩
  intro x y hy
  have hc : y ∈ orbitCore g A.γ x :=
    fun n => (hy n).trans ((half_lt_self hb).le.trans (min_le_left _ _))
  have hd : dist x y < b :=
    lt_of_le_of_lt ((dist_comm x y).le.trans (hy 0)) (half_lt_self hb)
  obtain ⟨hδ, hsmall⟩ := lt_min_iff.mp (lt_min_iff.mp hd).2
  have H := A.short hc hδ
  exact ⟨A.asymptotic H, (A.leafDist_le H).trans_lt
    ((mul_comm _ _).trans_lt ((lt_div_iff₀ A.C_pos).mp hsmall))⟩

/-- Nearby centers have intersecting stable and unstable balls at any
prescribed positive intrinsic radii. -/
theorem small_intersections (hs : Dynamics.HasTwoSidedShadowing g) {r s : ℝ}
    (hr : 0 < r) (hs' : 0 < s) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x y, dist x y < ε →
      (leafBall (fun x z => Asymptotic g z x) A.leafDist x r ∩
        leafBall (fun y z => Asymptotic g.symm z y) U.leafDist y s).Nonempty := by
  obtain ⟨a, ha, hA⟩ := A.core_subset_leafBall hr
  obtain ⟨b, hb, hU⟩ := U.core_subset_leafBall hs'
  obtain ⟨ε, hε, hB⟩ := bracket_of_shadowing hs (lt_min ha hb)
  refine ⟨ε, hε, ?_⟩
  intro x y hxy
  obtain ⟨z, hz, hw⟩ := hB x y hxy
  exact ⟨z, hA x (fun n => (hz n).trans (min_le_left _ _)),
    hU y (fun n => (hw n).trans (min_le_right _ _))⟩

/-- The local product boxes required by the backward volume argument. -/
theorem boxes (hs : Dynamics.HasTwoSidedShadowing g) (z : M) :
    ∃ V : Set M, IsOpen V ∧ z ∈ V ∧
      ∀ w ∈ V, ∀ r ∈ V, ∃ y ∈ leafBall (fun x y => Asymptotic g y x) A.leafDist w (1/4),
        Asymptotic g.symm y r ∧ U.leafDist r y ≤ 1 := by
  obtain ⟨ε, hε, hB⟩ := A.small_intersections U hs (show (0 : ℝ) < 1/4 by norm_num) zero_lt_one
  refine ⟨ball z (ε / 2), isOpen_ball, mem_ball_self (half_pos hε), ?_⟩
  intro w hw r hr
  have hwr : dist w r < ε := (dist_triangle w z r).trans_lt
    ((add_lt_add (mem_ball.mp hw) ((dist_comm z r).trans_lt (mem_ball.mp hr))).trans_eq
      (add_halves ε))
  obtain ⟨y, hy, hyr⟩ := hB w r hwr
  exact ⟨y, hy, hyr.1, hyr.2.le⟩

/-- The intrinsic ball is contained in the ambient orbit core at the same radius. -/
theorem leafBall_subset_core (x : M) (r : ℝ) :
    leafBall (fun x y => Asymptotic g y x) A.leafDist x r ⊆ orbitCore g r x := by
  rintro y ⟨hy, hd⟩ n
  have H := A.realizes hy
  rw [dist_comm]
  exact (H.estimate n).trans
    ((mul_le_of_le_one_left H.nonneg (pow_le_one₀ A.nonneg A.lt.le)).trans hd.le)

/-- Small intrinsic products have at most one intersection point. -/
theorem intersection_subsingleton {r s : ℝ} (hr : 2 * r ≤ A.γ) (hs : 2 * s ≤ A.γ)
    (x y : M) :
    (leafBall (fun x z => Asymptotic g z x) A.leafDist x r ∩
      leafBall (fun y z => Asymptotic g.symm z y) U.leafDist y s).Subsingleton := by
  have hm : 2 * max r s ≤ A.γ := by
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    exact max_le hr hs
  have hsub : leafBall (fun x z => Asymptotic g z x) A.leafDist x r ∩
      leafBall (fun y z => Asymptotic g.symm z y) U.leafDist y s ⊆
      orbitCore g (max r s) x ∩ orbitCore g.symm (max r s) y := by
    rintro z ⟨hz, hw⟩
    exact ⟨fun n => (A.leafBall_subset_core x r hz n).trans (le_max_left _ _),
      fun n => (U.leafBall_subset_core y s hw n).trans (le_max_right _ _)⟩
  intro p hp q hq
  exact bracket_subsingleton A.toOrbitRates.expansive hm x y (hsub hp) (hsub hq)

end PathAtlas
end OneSided
