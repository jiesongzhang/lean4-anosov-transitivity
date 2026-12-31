module

public import OneSided.AtlasVolume

/-!
# Connected sets in a bounded part of a leaf

An ambient ball can meet several sheets of a global leaf. On a connected
subset with uniformly bounded intrinsic distance from one point, a small
ambient bound keeps the whole set in a single local orbit core. The
intrinsic bound need not be uniform over the family of connected sets.
-/

@[expose] public section

open Set Function Metric Filter Topology
namespace OneSided.PathAtlas

variable {M : Type} [MetricSpace M] {g : M ≃ₜ M} (A : PathAtlas g)
  {X : Type*} [TopologicalSpace X]

/-- Arbitrarily late times are controlled by reachability. At every
positive time, membership in the core gives strict slack. -/
theorem core_of_connected [PreconnectedSpace X] (f : X → M) (hf : Continuous f) (o : X)
    (hd : ∀ x, dist (f x) (f o) ≤ A.γ)
    {L : ℝ} (hb : ∀ x, Reach g A.θ L (f o) (f x)) :
    ∀ x, f x ∈ orbitCore g A.γ (f o) := by
  let S := {x | f x ∈ orbitCore g A.γ (f o)}
  have hc : IsClosed S := by
    change IsClosed {x | ∀ n : ℕ, dist (g^[n] (f x)) (g^[n] (f o)) ≤ A.γ}
    rw [ofPred_forall]
    exact isClosed_iInter fun n =>
      isClosed_le (((g.continuous.iterate n).comp hf).dist continuous_const) continuous_const
  have ht : Tendsto (fun n : ℕ => A.θ ^ n * L) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one A.nonneg A.lt).mul_const L
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually_lt_const A.radius_pos)
  have ho : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have hsmall : ∀ᶠ y in 𝓝 x, ∀ n : Fin N,
        dist (g^[n.val] (f y)) (g^[n.val] (f o)) ≤ A.γ := by
      apply eventually_all.mpr
      intro n
      by_cases hn : n.val = 0
      · exact Eventually.of_forall fun y => by simpa [hn] using hd y
      have he := (A.contract _ _ _ hx (A.core_center _) n.val).trans
        (mul_le_mul_of_nonneg_left (hd x) (pow_nonneg A.nonneg _))
      have he' : dist (g^[n.val] (f x)) (g^[n.val] (f o)) < A.γ := he.trans_lt
        (mul_lt_of_lt_one_left A.radius_pos (pow_lt_one₀ A.nonneg A.lt hn))
      exact ((((g.continuous.iterate n.val).comp hf).dist continuous_const).continuousAt.eventually
        (gt_mem_nhds he')).mono fun y hy => le_of_lt hy
    filter_upwards [hsmall] with y hy
    intro n
    by_cases hn : n < N
    · exact hy ⟨n,hn⟩
    exact ((hb y).symm.estimate n).trans (hN n (not_lt.mp hn)).le
  have hall := IsClopen.eq_univ ⟨hc,ho⟩ ⟨o,A.core_center _⟩
  exact fun x => show x ∈ S from hall.symm ▸ mem_univ x

theorem core_of_preconnected {s : Set X} (hs : IsPreconnected s)
    {f : X → M} (hf : ContinuousOn f s) {o : X} (ho : o ∈ s)
    (hd : ∀ x ∈ s, dist (f x) (f o) ≤ A.γ)
    {L : ℝ} (hb : ∀ x ∈ s, Reach g A.θ L (f o) (f x)) :
    ∀ x ∈ s, f x ∈ orbitCore g A.γ (f o) := by
  let _ := isPreconnected_iff_preconnectedSpace.mp hs
  exact fun x hx => A.core_of_connected (s.domRestrict f) (continuousOn_iff_continuous_domRestrict.mp hf)
    ⟨o,ho⟩ (fun y => hd y y.property) (fun y => hb y y.property) ⟨x,hx⟩

/-- Choose one scale that gives ambient and intrinsic bounds simultaneously. -/
noncomputable def window : ℝ := min A.γ (min (A.δ / 2) (1 / A.C))

theorem window_pos : 0 < A.window :=
  lt_min A.radius_pos (lt_min (half_pos A.small_pos) (one_div_pos.mpr A.C_pos))

theorem short_of_preconnected {s : Set X} (hs : IsPreconnected s)
    {f : X → M} (hf : ContinuousOn f s) {o : X} (ho : o ∈ s)
    (hd : ∀ x ∈ s, dist (f x) (f o) ≤ A.window)
    {L : ℝ} (hb : ∀ x ∈ s, Reach g A.θ L (f o) (f x)) :
    ∀ x ∈ s, Reach g A.θ 1 (f o) (f x) := by
  have hc := A.core_of_preconnected hs hf ho
    (fun x hx => (hd x hx).trans (min_le_left _ _)) hb
  intro x hx
  have h := (dist_comm _ _).le.trans (hd x hx)
  have h' := le_min_iff.mp (le_min_iff.mp h).2
  exact (A.short (hc x hx) (h'.1.trans_lt (half_lt_self A.small_pos))).mono A.nonneg
    ((mul_comm _ _).trans_le ((le_div_iff₀ A.C_pos).mp h'.2))

end OneSided.PathAtlas
