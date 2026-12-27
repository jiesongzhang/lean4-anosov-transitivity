module

public import OneSided.LeafDynamics
public import OneSided.LeafBalls
public import OneSided.Volume

/-!
# Intrinsic leaf balls as ambient sets

The distance below is used only on pairs on a common stable leaf. The
ambient sets defined by bounding the distance are measurable without any
choice of charts. Uniform nontriviality of the leaves at a single scale
suffices for the realization of every prescribed intrinsic radius.
-/

@[expose] public section

open Set Metric Function unitInterval Filter Topology
namespace OneSided.PathAtlas

variable {M : Type} [MetricSpace M] {g : M ≃ₜ M} (A : PathAtlas g)

/-- The ambient two-point function used on stable pairs. -/
noncomputable def leafDist (x y : M) : ℝ := sInf {L | Reach g A.θ L x y}

include A in
theorem trans {x y z : M} (hxy : Asymptotic g y x) (hyz : Asymptotic g z y) :
    Asymptotic g z x := by
  obtain ⟨_,hx⟩ := A.finite hxy
  obtain ⟨_,hy⟩ := A.finite hyz
  exact A.asymptotic (hx.join hy A.nonneg hx.nonneg hy.nonneg)

variable [CompactSpace M]

theorem leafDist_eq {x : M} (p q : OrbitLeaf A x) :
    A.leafDist p.pt q.pt = dist p q := rfl

theorem realizes {x y : M} (hy : Asymptotic g y x) : Reach g A.θ (A.leafDist x y) x y :=
  (OrbitLeaf.center A x).reach_dist ⟨y,hy⟩

theorem leafDist_le {x y : M} {L : ℝ} (h : Reach g A.θ L x y) :
    A.leafDist x y ≤ L :=
  (OrbitLeaf.center A x).dist_le ⟨y,A.asymptotic h⟩ h

theorem ambient_dist (x y : M) (hxy : Asymptotic g y x) :
    dist x y ≤ A.leafDist x y := (A.realizes hxy).lower

theorem triangle (x y z : M) (hxy : Asymptotic g y x) (hyz : Asymptotic g z y) :
    |A.leafDist x z - A.leafDist x y| ≤ A.leafDist y z := by
  let p := OrbitLeaf.center A x
  let q : OrbitLeaf A x := ⟨y,hxy⟩
  let r : OrbitLeaf A x := ⟨z,A.trans hxy hyz⟩
  change |dist p r - dist p q| ≤ dist q r
  rw [dist_comm p r, dist_comm p q, dist_comm q r]
  exact abs_dist_sub_le r q p

theorem leaf_contract (x y : M) (hxy : Asymptotic g y x) :
    Asymptotic g (g y) (g x) ∧ A.leafDist (g x) (g y) ≤ A.θ * A.leafDist x y := by
  have h := (A.realizes hxy).forward
  exact ⟨A.asymptotic h,A.leafDist_le h⟩

theorem inverse_lip (x y : M) (hxy : Asymptotic g y x) :
    Asymptotic g (g.symm y) (g.symm x) ∧
      A.leafDist (g.symm x) (g.symm y) ≤ A.H * A.leafDist x y := by
  have h : Reach g A.θ (A.leafDist x y) (g (g.symm x)) (g (g.symm y)) := by
    simpa only [g.apply_symm_apply] using A.realizes hxy
  have hh := h.pull A.nonneg h.nonneg A.H_ge A.product A.inverse
  exact ⟨A.asymptotic hh,A.leafDist_le hh⟩

/-- Closed balls on stable pairs are the closed sublevels of reachability. -/
theorem reach_iff (x y : M) (L : ℝ) :
    Reach g A.θ L x y ↔ Asymptotic g y x ∧ A.leafDist x y ≤ L :=
  ⟨fun h => ⟨A.asymptotic h,A.leafDist_le h⟩,
   fun h => (A.realizes h.1).mono A.nonneg h.2⟩

/-- The union includes radii below zero, where the corresponding sets are empty. -/
theorem leafBall_eq_iUnion (x : M) (r : ℝ) :
    leafBall (fun x y => Asymptotic g y x) A.leafDist x r =
      ⋃ n : ℕ, {y | Reach g A.θ (r - 1 / ((n : ℝ) + 1)) x y} := by
  ext y
  rw [mem_iUnion]
  constructor
  · rintro ⟨hy,hd⟩
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hd)
    exact ⟨n,(A.reach_iff _ _ _).mpr ⟨hy, by linarith only [hn]⟩⟩
  · rintro ⟨n,hn⟩
    obtain ⟨hy,hd⟩ := (A.reach_iff _ _ _).mp hn
    exact ⟨hy,hd.trans_lt (sub_lt_self _ (by positivity))⟩

theorem measurableSet_leafBall [MeasurableSpace M] [BorelSpace M] (x : M) (r : ℝ) :
    MeasurableSet (leafBall (fun x y => Asymptotic g y x) A.leafDist x r) := by
  rw [A.leafBall_eq_iUnion]
  apply MeasurableSet.iUnion
  intro n
  have hc : IsClosed {y | Reach g A.θ (r - 1 / ((n : ℝ) + 1)) x y} :=
    (reach_closed g A.θ).preimage
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  exact hc.measurableSet

/-- A uniform ambient separation on the leaves through the forward orbit
produces points arbitrarily far away in the original intrinsic leaf. -/
theorem radial (h : ∃ ε : ℝ, 0 < ε ∧ ∀ x, ∃ y, Asymptotic g y x ∧ ε ≤ dist x y)
    (x : M) (t : ℝ) (ht : 0 ≤ t) : ∃ y, Asymptotic g y x ∧ A.leafDist x y = t := by
  obtain ⟨ε,hε,sep⟩ := h
  have htend : Tendsto (fun n : ℕ => A.θ ^ n * t) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one A.nonneg A.lt).mul_const t
  obtain ⟨n,hn⟩ := (htend.eventually_lt_const hε).exists
  obtain ⟨y,hy,hd⟩ := sep (g^[n] x)
  let p := OrbitLeaf.center A x
  let q := (OrbitLeaf.iterate A x n).symm ⟨y,hy⟩
  have hfar : t ≤ dist p q := by
    by_contra! hsmall
    have hnear := ((OrbitLeaf.iterate_contract n p q).trans
      (mul_le_mul_of_nonneg_left hsmall.le (pow_nonneg A.nonneg n))).trans_lt hn
    have hdist := ((OrbitLeaf.iterate A x n p).ambient_le _).trans_lt hnear
    rw [OrbitLeaf.iterate_pt,show OrbitLeaf.iterate A x n q = ⟨y,hy⟩ from
      (OrbitLeaf.iterate A x n).apply_symm_apply _] at hdist
    exact hd.not_gt hdist
  obtain ⟨c,hc,hp,hq,_⟩ := OrbitLeaf.segments A x p q
  have hcont : Continuous (fun s => dist p (c s)) := continuous_const.dist hc
  have hb : t ∈ Icc (dist p (c 0)) (dist p (c 1)) := by
    rw [hp,hq,dist_self]
    exact ⟨ht,hfar⟩
  obtain ⟨s,_,hs⟩ := isPreconnected_univ.intermediate_value (mem_univ (0 : I))
    (mem_univ (1 : I)) hcont.continuousOn hb
  exact ⟨(c s).pt,(c s).stable,hs⟩

end OneSided.PathAtlas
