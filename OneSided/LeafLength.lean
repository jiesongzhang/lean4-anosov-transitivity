module

public import OneSided.OrbitDistance
public import OneSided.Energy

/-!
# The leaf metric as an ambient path distance

For paths continuous in the leaf topology it suffices to control the
ambient speed at time zero. A subdivision subordinate to the orbit cores
then gives the same bound rescaled at every forward time. In particular
the leaf distance is the least ambient Lipschitz constant of such paths
with prescribed endpoints.
-/

@[expose] public section

open Set Metric Function unitInterval
namespace OneSided.OrbitLeaf

private theorem interval_segments : HasSegments I := by
  intro a b
  refine ⟨Icc.convexComb a b, Icc.continuous_convexComb a b, Icc.convexComb_zero _ _,
    Icc.convexComb_one _ _, ?_⟩
  intro s t hst
  simp only [Subtype.dist_eq, Real.dist_eq, Icc.coe_convexComb]
  apply le_of_eq
  rw [← abs_of_nonneg (sub_nonneg.mpr (show (s : ℝ) ≤ (t : ℝ) from hst)), ← abs_mul]
  congr 1
  ring

variable {M : Type} [MetricSpace M] [CompactSpace M] {g : M ≃ₜ M}
  {A : PathAtlas g} {x : M} {L : ℝ}

/-- A short leafwise displacement stays in the orbit core of its center. -/
theorem core_of_dist_le (p q : OrbitLeaf A x) (hpq : dist p q ≤ A.γ) :
    p.pt ∈ orbitCore g A.γ q.pt := by
  intro n
  exact ((p.reach_dist q).estimate n).trans
    ((mul_le_of_le_one_left dist_nonneg (pow_le_one₀ A.nonneg A.lt.le)).trans hpq)

/-- An ambient speed bound on a leaf-continuous curve implies all forward bounds. -/
theorem ambient_path (c : I → OrbitLeaf A x) (hc : Continuous c)
    (hL : ∀ s t, dist (c s).pt (c t).pt ≤ L * dist s t) :
    OrbitPath g A.θ L (c 0).pt (c 1).pt (fun t => (c t).pt) := by
  have hpos : 0 ≤ L := by
    simpa [Subtype.dist_eq, Real.dist_eq] using dist_nonneg.trans (hL 0 1)
  refine ⟨rfl,rfl,?_⟩
  intro n s t
  let f (z : I) := g^[n] (c z).pt
  let v (z : I) := dist (f z) (f t)
  have hloc : ∀ u : I, ∃ U : Set I, IsOpen U ∧ u ∈ U ∧
      ∀ a ∈ U, ∀ b ∈ U, v a - v b ≤ A.θ ^ n * L * dist a b := by
    intro u
    refine ⟨c ⁻¹' ball (c u) A.γ, isOpen_ball.preimage hc, mem_ball_self A.radius_pos, ?_⟩
    intro a ha b hb
    have ha' := core_of_dist_le (c a) (c u) (mem_ball.mp ha).le
    have hb' := core_of_dist_le (c b) (c u) (mem_ball.mp hb).le
    apply (sub_le_iff_le_add.mpr (dist_triangle (f a) (f b) (f t))).trans
    rw [mul_assoc]
    exact (A.contract _ _ _ ha' hb' n).trans
      (mul_le_mul_of_nonneg_left (hL a b) (pow_nonneg A.nonneg n))
  have h := interval_segments.global_bound (mul_nonneg (pow_nonneg A.nonneg n) hpos) hloc s t
  simpa only [v, f, dist_self, sub_zero] using h

/-- Bounding just the ambient speed suffices to bound the intrinsic distance. -/
theorem dist_le_of_ambient_path (c : I → OrbitLeaf A x) (hc : Continuous c)
    (hL : ∀ s t, dist (c s).pt (c t).pt ≤ L * dist s t) :
    dist (c 0) (c 1) ≤ L :=
  (c 0).dist_le (c 1) ⟨_,ambient_path c hc hL⟩

/-- The ambient Lipschitz constant also controls all intrinsic subarcs. -/
theorem subarc_bound (c : I → OrbitLeaf A x) (hc : Continuous c)
    (hL : ∀ s t, dist (c s).pt (c t).pt ≤ L * dist s t) (s t : I) :
    dist (c s) (c t) ≤ L * dist s t :=
  (c s).dist_le (c t) ((ambient_path c hc hL).subarc s t)

/-- The least ambient speed bound is attained by a leaf-continuous path. -/
theorem least_ambient_speed (p q : OrbitLeaf A x) :
    IsLeast {L : ℝ | ∃ c : I → OrbitLeaf A x, Continuous c ∧ c 0 = p ∧ c 1 = q ∧
      ∀ s t, dist (c s).pt (c t).pt ≤ L * dist s t} (dist p q) := by
  constructor
  · obtain ⟨c,hc⟩ := p.reach_dist q
    obtain ⟨R,hR⟩ := A.finite p.stable
    have hstable (t : I) : Asymptotic g (c t) x := by
      have hsub : Reach g A.θ (dist p q * dist 0 t) p.pt (c t) := by
        simpa only [hc.1] using hc.subarc 0 t
      exact A.asymptotic (hR.join hsub A.nonneg hR.nonneg hsub.nonneg)
    let d (t : I) : OrbitLeaf A x := ⟨c t, hstable t⟩
    have hd : LipschitzWith ⟨dist p q, dist_nonneg⟩ d :=
      LipschitzWith.of_dist_le_mul fun s t => (d s).dist_le (d t) (hc.subarc s t)
    refine ⟨d, hd.continuous, OrbitLeaf.ext hc.1, OrbitLeaf.ext hc.2.1, ?_⟩
    exact fun s t => (hc.subarc s t).lower
  · rintro L ⟨c,hc,rfl,rfl,hL⟩
    exact dist_le_of_ambient_path c hc hL

theorem dist_eq_sInf (p q : OrbitLeaf A x) :
    dist p q = sInf {L : ℝ | ∃ c : I → OrbitLeaf A x, Continuous c ∧ c 0 = p ∧ c 1 = q ∧
      ∀ s t, dist (c s).pt (c t).pt ≤ L * dist s t} :=
  (p.least_ambient_speed q).csInf_eq.symm

end OneSided.OrbitLeaf
