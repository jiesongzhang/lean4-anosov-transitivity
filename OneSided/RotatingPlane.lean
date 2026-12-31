module

public import OneSided.AffineStable
public import Mathlib.Analysis.Complex.Basic

/-!
# A nonexpanding model plane lands in the actual stable subgroup

Use the local stable criterion on the compact base. An entire small disk
of complex parameters stays in a single inverse chart under iteration.
The orbit core bound on the base gives convergence, including in the
borderline case of a putative unit-modulus eigenvalue.
-/

@[expose] public section
noncomputable section
open Set Function Filter Topology Metric

namespace OneSided.AffineCover
variable {G Γ : Type*} [Group G] [TopologicalSpace G] [Group Γ]
    {X : Type} [MetricSpace X] [CompactSpace X] {f : X ≃ₜ X} (D : AffineCover f G Γ)

/-- Convergence of the projection suffices for an orbit contained in an
inverse chart of the group covering. -/
theorem trapped_convergence {N : ℕ} (hN : 0 < N) (A : PathAtlas (power f N))
    (Y : ℂ → G) (hc : Continuous Y) (h0 : Y 0 = 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) (hY : ∀ c, D.L (Y c) = Y (z*c)) :
    ∀ᶠ c in 𝓝 (0 : ℂ), Tendsto (fun n : ℕ => D.L^[n] (Y c)) atTop (𝓝 1) := by
  obtain ⟨e,h1,he⟩ := D.covering.isLocalHomeomorph 1
  have hin : ∀ᶠ c in 𝓝 (0 : ℂ), Y c ∈ e.source :=
    hc.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds (by rwa [h0]))
  have hdist : ∀ᶠ c in 𝓝 (0 : ℂ), dist (D.p (Y c)) (D.p 1) < A.γ := by
    have h := (D.covering.continuous.comp hc).tendsto 0
    rw [comp_apply,h0] at h
    exact Metric.tendsto_nhds.mp h _ A.radius_pos
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (hin.and hdist)
  filter_upwards [ball_mem_nhds (0 : ℂ) hδ] with c hsmall
  have hiter (n : ℕ) : D.L^[n] (Y c) = Y (z^n*c) := by
    induction n with
    | zero => simp
    | succ n ih => rw [iterate_succ_apply',ih,hY,pow_succ',mul_assoc]
  have hn (n : ℕ) : D.L^[n] (Y c) ∈ e.source ∧
      dist (D.p (D.L^[n] (Y c))) (D.p 1) < A.γ := by
    rw [hiter]
    apply hball
    rw [mem_ball,dist_zero_right,norm_mul,norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg c) (pow_le_one₀ (norm_nonneg _) hz)).trans_lt
      (by simpa only [mem_ball,dist_zero_right] using hsmall)
  have hcore : D.p (Y c) ∈ orbitCore (power f N) A.γ (D.p 1) := by
    intro k
    change dist ((⇑f)^[N]^[k] _) ((⇑f)^[N]^[k] _) ≤ _
    rw [← iterate_mul,D.fixed,← D.project_iterate]
    exact (hn _).2.le
  obtain ⟨_,hb⟩ := A.core_bound
  have ht := (D.stable_iff _).mp ((asymptotic_power_iff f hN _ _).mp
    (A.asymptotic (hb _ _ hcore)))
  have h1' : D.p 1 ∈ e.target := by rw [he]; exact e.map_source h1
  have hh := (e.symm.continuousAt h1').tendsto.comp ht
  rw [show e.symm (D.p 1) = 1 by rw [he,e.left_inv h1]] at hh
  apply hh.congr
  intro n
  change e.symm (f^[n] (D.p (Y c))) = D.L^[n] (Y c)
  rw [← D.project_iterate,he,e.left_inv (hn n).1]

end OneSided.AffineCover
