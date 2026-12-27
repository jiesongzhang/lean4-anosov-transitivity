module

public import OneSided.OrbitDistance
public import OneSided.Plaques

/-!
# Proper geodesic stable sets

Every bounded intrinsic ball can be advanced into a single compact
forward orbit core. Its lift back to the stable set is continuous by the
short arc estimate. Compactness here concerns the intrinsic topology.
-/

@[expose] public section

open Set Function Metric Filter Topology unitInterval
namespace OneSided

variable {M : Type} [MetricSpace M] [CompactSpace M] {g : M ≃ₜ M} {A : PathAtlas g}
  {x : M}

namespace OrbitLeaf

/-- Recenter the stable carrier at any point reached from a point of the leaf. -/
def fromPoint (p : OrbitLeaf A x) (z : M) (hz : ∃ L, Reach g A.θ L p.pt z) :
    OrbitLeaf A x :=
  ⟨z, by
    obtain ⟨_,hx⟩ := A.finite p.stable
    obtain ⟨_,hy⟩ := hz
    exact A.asymptotic (hx.join hy A.nonneg hx.nonneg hy.nonneg)⟩

/-- Restricting an optimal path to a subinterval gives its optimal
endpoint bound in the intrinsic metric itself. -/
theorem segments (A : PathAtlas g) (x : M) : HasSegments (OrbitLeaf A x) := by
  intro p q
  obtain ⟨c,hc⟩ := p.reach_dist q
  have hz (t : I) : ∃ L, Reach g A.θ L p.pt (c t) := by
    have ht := hc.subarc 0 t
    rw [hc.1] at ht
    exact ⟨_,ht⟩
  let a (t : I) := p.fromPoint (c t) (hz t)
  have he (s t : I) : dist (a s) (a t) ≤ dist p q * dist s t :=
    (a s).dist_le (a t) (hc.subarc s t)
  have hl : LipschitzWith ⟨dist p q,dist_nonneg⟩ a := LipschitzWith.of_dist_le_mul he
  refine ⟨a,hl.continuous,OrbitLeaf.ext hc.1, OrbitLeaf.ext hc.2.1, ?_⟩
  intro s t hst
  have h := he t s
  rw [dist_comm (a t),Subtype.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (show (s : ℝ) ≤ (t : ℝ) from hst))] at h
  exact h

omit [CompactSpace M] in
private theorem core_closed (A : PathAtlas g) (z : M) : IsClosed (orbitCore g A.γ z) := by
  unfold orbitCore
  rw [ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le
    ((g.continuous.iterate i).dist continuous_const) continuous_const

omit [CompactSpace M] in
/-- On a compact orbit core, nearby points are close for the intrinsic
metric after pulling back by any fixed number of iterates. -/
theorem core_pullback (A : PathAtlas g) (n : ℕ) {z u v : M}
    (hu : u ∈ orbitCore g A.γ z) (hv : v ∈ orbitCore g A.γ z)
    (h : dist u v < min A.δ A.γ) :
    Reach g A.θ (A.H ^ n * A.C * dist u v) (g.symm^[n] u) (g.symm^[n] v) := by
  have hc : v ∈ orbitCore g A.γ u := by
    intro i
    apply (A.contract _ _ _ hv hu i).trans
    apply (mul_le_of_le_one_left dist_nonneg (pow_le_one₀ A.nonneg A.lt.le)).trans
    exact (dist_comm _ _).le.trans (lt_min_iff.mp h).2.le
  have hf : LeftInverse (⇑g) (⇑g.symm) := g.right_inv
  have hr := A.short hc (lt_min_iff.mp h).1
  rw [mul_assoc]
  apply Reach.pull_iterate (n := n) _ A.nonneg hr.nonneg A.H_ge A.product A.inverse
  rwa [hf.iterate n, hf.iterate n]

theorem compact_ball (p : OrbitLeaf A x) (r : ℝ) : IsCompact (closedBall p r) := by
  have ht : Tendsto (fun n : ℕ => A.θ^n * r) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one A.nonneg A.lt).mul_const r
  obtain ⟨n,hn⟩ := (ht.eventually_lt_const A.radius_pos).exists
  let K := orbitCore g A.γ (g^[n] p.pt)
  have : CompactSpace K := isCompact_iff_compactSpace.mp (core_closed A _).isCompact
  have hf : LeftInverse (⇑g) (⇑g.symm) := g.right_inv
  have hb : LeftInverse (⇑g.symm) (⇑g) := g.left_inv
  have reachable (z : K) : ∃ L, Reach g A.θ L p.pt (g.symm^[n] z.val) := by
    obtain ⟨R,hR⟩ := A.core_bound
    have hr := hR _ _ z.property
    refine ⟨A.H ^ n * R, ?_⟩
    apply Reach.pull_iterate (n := n) _ A.nonneg hr.nonneg A.H_ge A.product A.inverse
    rwa [hf.iterate n]
  let lift (z : K) := p.fromPoint (g.symm^[n] z.val) (reachable z)
  have cont : Continuous lift := by
    apply Metric.continuous_iff.mpr
    intro z ε hε
    have hH : 0 < A.H := zero_lt_one.trans_le A.H_ge
    have hC : 0 < A.H^n * A.C := mul_pos (pow_pos hH n) A.C_pos
    refine ⟨min (min A.δ A.γ) (ε / (A.H^n * A.C)),
      lt_min (lt_min A.small_pos A.radius_pos) (div_pos hε hC), ?_⟩
    intro w hw
    obtain ⟨hsmall,hε'⟩ := lt_min_iff.mp hw
    apply ((lift w).dist_le (lift z) (core_pullback A n w.property z.property hsmall)).trans_lt
    exact (mul_comm _ _).trans_lt ((lt_div_iff₀ hC).mp hε')
  apply (isCompact_range cont).of_isClosed_subset isClosed_closedBall
  intro q hq
  have hmem : g^[n] q.pt ∈ K := by
    intro k
    rw [← iterate_add_apply,← iterate_add_apply,add_comm k n]
    apply ((q.reach_dist p).estimate (n+k)).trans
    rw [pow_add,mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left dist_nonneg (pow_le_one₀ A.nonneg A.lt.le)).trans
        (mem_closedBall.mp hq)) (pow_nonneg A.nonneg n)) hn.le
  exact ⟨⟨_,hmem⟩,OrbitLeaf.ext (hb.iterate n q.pt)⟩

instance proper : ProperSpace (OrbitLeaf A x) := ⟨compact_ball⟩

end OrbitLeaf
end OneSided
