module

public import OneSided.CoverSeparation
public import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# Uniform equivalence in the two intrinsic stable metrics

The projection is considered on the stable subgroup alone. The intrinsic
metric on its image may be defined using any admissible positive power of
the original map. Neither direction assumes any smoothness of the topological
conjugacy. A bounded-distance assertion on both leaves follows by subdivision.
-/

@[expose] public section
noncomputable section
open Function Filter Topology Set Metric
namespace OneSided.AffineCover

variable {G Γ : Type*} [Group G] [TopologicalSpace G] [Group Γ] [IsTopologicalGroup G]
    [LocallyCompactSpace G] {X : Type} [MetricSpace X] [CompactSpace X]
    {f : X ≃ₜ X} (D : AffineCover f G Γ) {N : ℕ} (A : PathAtlas (power f N))
    {S : Type*} [Group S] [MetricSpace S] [IsTopologicalGroup S] [IsIsometricSMul S S]
    (I : ModelStable D.L S) (hN : 0 < N)

omit [IsIsometricSMul S S] in
/-- A common radius works for all forward times and all base points. -/
theorem uniform_images [ProperSpace S] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ u in 𝓝 (1 : S), ∀ x : S, ∀ k : ℕ,
      dist (f^[k] (D.p (I.incl (x*u)))) (f^[k] (D.p (I.incl x))) < ε := by
  let a (n : ℕ) (s : S) := D.L^[n] (I.incl s)
  have hm (n : ℕ) (s t : S) : a n (s*t) = a n s * a n t := by
    unfold a
    rw [map_mul,iterate_map_mul]
  have hc (n : ℕ) : Continuous (a n) :=
    (D.L.toHomeomorph.continuous.iterate n).comp I.embedding.continuous
  have he := stable_equicontinuity a hm hc (D.incl_stable I) (D.uniform_projection hε)
  filter_upwards [he] with u hu x k
  rw [← D.project_iterate,← D.project_iterate,map_mul,iterate_map_mul]
  exact hu k _

/-- Projection to the orbit leaf is uniformly continuous for its intrinsic
metric, which is in general stronger than the ambient subspace metric. -/
theorem uniform_fromStable [ProperSpace S] : UniformContinuous (D.fromStable A I hN) := by
  apply Metric.uniformContinuous_iff.mpr
  intro ε hε
  let b := min A.γ (min A.δ (ε / A.C))
  have hb : 0 < b := lt_min A.radius_pos (lt_min A.small_pos (div_pos hε A.C_pos))
  obtain ⟨δ,hδ,hu⟩ := Metric.mem_nhds_iff.mp (D.uniform_images I hb)
  refine ⟨δ,hδ,?_⟩
  intro s t hst
  have hd : t⁻¹ * s ∈ ball (1 : S) δ := by
    rw [mem_ball,← dist_mul_left t, mul_inv_cancel_left,mul_one]
    exact hst
  have h (k : ℕ) : dist (f^[k] (D.p (I.incl s))) (f^[k] (D.p (I.incl t))) < b := by
    have hh := hu hd t k
    rwa [mul_inv_cancel_left] at hh
  have hs : D.p (I.incl s) ∈ orbitCore (power f N) A.γ (D.p (I.incl t)) := by
    intro k
    change dist ((⇑f)^[N]^[k] _) ((⇑f)^[N]^[k] _) ≤ _
    rw [← iterate_mul]
    exact (h _).le.trans (min_le_left _ _)
  have h0 : dist (D.p (I.incl t)) (D.p (I.incl s)) < min A.δ (ε / A.C) :=
    (dist_comm _ _).trans_lt ((h 0).trans_le (min_le_right _ _))
  rw [dist_comm]
  exact (OrbitLeaf.dist_le _ _ (A.short hs (lt_min_iff.mp h0).1)).trans_lt
    ((lt_div_iff₀' A.C_pos).mp (lt_min_iff.mp h0).2)

omit [IsTopologicalGroup S] in
theorem uniform_inverse : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s t : S,
    dist (D.fromStable A I hN s) (D.fromStable A I hN t) < δ → dist s t < ε := by
  intro ε hε
  have hn := ball_mem_nhds (1 : S) hε
  rw [I.embedding.isInducing.nhds_eq_comap, map_one] at hn
  obtain ⟨U,hU,hsub⟩ := mem_comap.mp hn
  obtain ⟨δ,hδ,ht⟩ := D.trap hU hN
  refine ⟨δ,hδ,?_⟩
  intro s t h
  have hu : I.incl (t⁻¹ * s) ∈ U := by
    apply ht (I.incl t) _ (D.incl_stable I _)
    intro k
    rw [← map_mul,mul_inv_cancel_left,iterate_mul]
    have est := ((D.fromStable A I hN s).reach_dist (D.fromStable A I hN t)).estimate k
    exact est.trans_lt ((mul_le_of_le_one_left dist_nonneg
      (pow_le_one₀ A.nonneg A.lt.le)).trans_lt h)
  have hv : t⁻¹ * s ∈ ball (1 : S) ε := hsub hu
  rwa [mem_ball,← dist_mul_left t,mul_inv_cancel_left,mul_one] at hv

variable [ProperSpace S]

/-- The restricted conjugacy P of Section 8, in intrinsic topologies. -/
def stableMap : OrbitLeaf A (D.p 1) ≃ₜ S :=
  let e := Equiv.ofBijective _ (D.fromStable_bijective hN A I)
  have h : UniformContinuous e.symm := by
    apply Metric.uniformContinuous_iff.mpr
    intro ε hε
    obtain ⟨δ,hδ,hu⟩ := D.uniform_inverse A I hN ε hε
    refine ⟨δ,hδ,?_⟩
    intro x y hxy
    apply hu
    change dist (e (e.symm x)) (e (e.symm y)) < δ
    rwa [e.apply_symm_apply,e.apply_symm_apply]
  ⟨e.symm,h.continuous,(D.uniform_fromStable A I hN).continuous⟩

theorem stableMap_symm (s : S) :
    ((D.stableMap A I hN).symm s).pt = D.p (I.incl s) := rfl

theorem stableMap_uniform : UniformContinuous (D.stableMap A I hN) := by
  apply Metric.uniformContinuous_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hu⟩ := D.uniform_inverse A I hN ε hε
  refine ⟨δ,hδ,?_⟩
  intro x y hxy
  apply hu
  let P := D.stableMap A I hN
  change dist (P.symm (P x)) (P.symm (P y)) < δ
  rwa [P.symm_apply_apply,P.symm_apply_apply]

theorem stableMap_uniform_symm : UniformContinuous (D.stableMap A I hN).symm :=
  D.uniform_fromStable A I hN

/-- Intertwining at time one, even though the metric uses a positive power. -/
theorem stableMap_conj (L : S ≃* S) (hL : Semiconj I.incl L D.L)
    (F : OrbitLeaf A (D.p 1) → OrbitLeaf A (D.p 1)) (hf : ∀ x, (F x).pt = f x.pt) :
    Semiconj (D.stableMap A I hN) F L := by
  let P := D.stableMap A I hN
  intro x
  obtain ⟨s,rfl⟩ := P.symm.surjective x
  change P (F (P.symm s)) = L (P (P.symm s))
  rw [P.apply_symm_apply]
  apply P.symm.injective
  rw [P.symm_apply_apply]
  unfold P
  apply OrbitLeaf.ext
  rw [hf,D.stableMap_symm,D.stableMap_symm,hL _,D.intertwine]

end OneSided.AffineCover
