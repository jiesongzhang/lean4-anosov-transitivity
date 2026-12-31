module

public import OneSided.CoverUniform
public import OneSided.AffineStable

/-!
# A uniform inverse estimate on the stable subgroup

For right increments in a fixed compact neighbourhood of the identity,
small projected distance forces the increment into any prescribed smaller
neighbourhood. Stable increments eventually enter the smaller neighbourhood.
Descending induction traps them there at every earlier block time.
-/

@[expose] public section
noncomputable section
open Function Filter Topology Set Metric

namespace OneSided.AffineCover

variable {G Γ : Type*} [Group G] [TopologicalSpace G] [Group Γ] [IsTopologicalGroup G]
    [LocallyCompactSpace G] {X : Type} [MetricSpace X] [CompactSpace X]
    {f : X ≃ₜ X} (D : AffineCover f G Γ)

omit [LocallyCompactSpace G] [CompactSpace X] in
/-- The identity is uniformly isolated in the fibres over compact sets. -/
theorem fibre_isolation {K : Set G} (hK : IsCompact K) :
    ∀ᶠ u in 𝓝 (1 : G), ∀ k ∈ K, D.p (k * u) = D.p k → u = 1 := by
  apply hK.eventually_forall_of_forall_eventually
  intro k _
  obtain ⟨V,ho,hk,hin⟩ := D.covering.isLocalHomeomorph.isLocallyInjective k
  have hc : Continuous (fun z : G × G => z.2 * z.1) := continuous_snd.mul continuous_fst
  have h1 : ∀ᶠ z : G × G in 𝓝 (1,k), z.2 * z.1 ∈ V :=
    hc.continuousAt.preimage_mem_nhds (by change V ∈ 𝓝 (k*1); rw [mul_one]; exact ho.mem_nhds hk)
  have h2 : ∀ᶠ z : G × G in 𝓝 (1,k), z.2 ∈ V :=
    continuous_snd.continuousAt.preimage_mem_nhds (ho.mem_nhds hk)
  filter_upwards [h1,h2] with z hz hv he
  exact mul_left_cancel ((hin hz hv he).trans (mul_one z.2).symm)

/-- Uniform separation for all vectors on a compact annulus. -/
theorem separation : ∃ C ∈ 𝓝 (1 : G), ∀ U ∈ 𝓝 (1 : G), ∃ δ : ℝ, 0 < δ ∧
    ∀ x u, u ∈ C → dist (D.p (x*u)) (D.p x) < δ → u ∈ U := by
  obtain ⟨K,hK,hcov⟩ := D.left_reps
  obtain ⟨C,⟨hn,hC⟩,hi⟩ := (compact_basis_nhds (1 : G)).mem_iff.mp (D.fibre_isolation hK)
  refine ⟨C,hn,?_⟩
  intro U hU
  let F (z : G × G) := dist (D.p (z.1 * z.2)) (D.p z.1)
  have hc : Continuous F :=
    (D.covering.continuous.comp (continuous_fst.mul continuous_snd)).dist
      (D.covering.continuous.comp continuous_fst)
  have hpos : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ z ∈ K ×ˢ (C \ interior U), δ < F z := by
    apply (hK.prod (hC.diff isOpen_interior)).eventually_forall_of_forall_eventually
    intro z hz
    have hnz : 0 < F z := dist_pos.mpr fun he =>
      hz.2.2 ((hi hz.2.1 z.1 hz.1 he).symm ▸ mem_interior_iff_mem_nhds.mpr hU)
    exact (continuous_fst.continuousAt.eventually_lt (hc.comp continuous_snd).continuousAt hnz)
  obtain ⟨δ,hδ,hδ'⟩ := ((hpos.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  refine ⟨δ,hδ',?_⟩
  intro x u hu hd
  obtain ⟨b,hb,k,hk,rfl⟩ := hcov x
  rw [mul_assoc,D.p_shift hb,D.p_shift hb] at hd
  by_contra h
  exact (hδ (k,u) ⟨hk,hu,fun hi => h (interior_subset hi)⟩).not_ge hd.le

/-- Pull back smallness along a subsequence of block times. This only
uses convergence of the *increment*, with no rate. -/
theorem trap {U : Set G} (hU : U ∈ 𝓝 (1 : G)) {N : ℕ} (hN : 0 < N) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x u : G,
      Tendsto (fun n : ℕ => D.L^[n] u) atTop (𝓝 1) →
      (∀ k, dist (f^[N*k] (D.p (x*u))) (f^[N*k] (D.p x)) < δ) → u ∈ U := by
  obtain ⟨C,hC,sep⟩ := D.separation
  have hcont : Continuous (D.L.symm^[N]) := D.L.symm.toHomeomorph.continuous.iterate _
  have hpre : (D.L.symm^[N]) ⁻¹' C ∈ 𝓝 (1 : G) :=
    hcont.continuousAt.preimage_mem_nhds (by rwa [iterate_map_one])
  let V := U ∩ (D.L.symm^[N]) ⁻¹' C
  have hV : V ∈ 𝓝 (1 : G) := inter_mem hU hpre
  obtain ⟨δ,hδ,hs⟩ := sep V hV
  refine ⟨δ,hδ,?_⟩
  intro x u hu hd
  have step (k : ℕ) (h : D.L^[N*(k+1)] u ∈ V) : D.L^[N*k] u ∈ V := by
    have h' : D.L.symm^[N] (D.L^[N*(k+1)] u) ∈ C := h.2
    have hinv : LeftInverse (⇑D.L.symm) D.L := D.L.symm_apply_apply
    rw [Nat.mul_succ, Nat.add_comm, iterate_add_apply, hinv.iterate N] at h'
    apply hs (D.L^[N*k] x) _ h'
    rw [← iterate_map_mul,D.project_iterate,D.project_iterate]
    exact hd k
  have ht : Tendsto (fun k => N*k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left k hN) tendsto_id
  obtain ⟨k,hk⟩ := ((hu.comp ht).eventually hV).exists
  have hzero (m : ℕ) (hm : D.L^[N*m] u ∈ V) : u ∈ V := by
    induction m with
    | zero => simpa using hm
    | succ m ih => exact ih (step m hm)
  exact (hzero k hk).1

end OneSided.AffineCover
