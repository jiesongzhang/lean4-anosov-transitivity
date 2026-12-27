module

public import OneSided.Bracket

/-!
# Uniform forward convergence of stable orbit cores

A pair of points that stays in a common orbit core for all integer times
must coincide by the backward contraction. Compactness then gives a single
time after which every forward core has small ambient diameter about its
center. No uniform modulus for the intrinsic leaf inclusions is required.
-/

@[expose] public section

open Function Set Metric Filter Topology
namespace OneSided.OrbitBrackets

variable {M : Type} [MetricSpace M] [CompactSpace M]
  {g : M ≃ₜ M} {S : M → Type} [∀ x, MetricSpace (S x)]
  {o : ∀ x, S x} {incl : ∀ x, S x → M}

/-- Every forward core at the bracket scale contracts uniformly in the ambient metric. -/
theorem core_decay (B : OrbitBrackets g S o incl) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, ∀ m ≥ n, ∀ (x w : M), w ∈ orbitCore g B.γ x →
      dist (g^[m] w) (g^[m] x) < δ := by
  let K := {p : M × M | p.2 ∈ orbitCore g B.γ p.1}
  let F := fun n : ℕ => K ∩ {p : M × M | δ ≤ dist p.2 p.1} ∩
    ⋂ k ≤ n, {p : M × M | dist (g.symm^[k] p.2) (g.symm^[k] p.1) ≤ B.γ}
  have hc : IsClosed K := by
    change IsClosed {p : M × M | ∀ n : ℕ, dist (g^[n] p.2) (g^[n] p.1) ≤ B.γ}
    rw [ofPred_forall]
    exact isClosed_iInter fun n => isClosed_le
      (((g.continuous.iterate n).comp continuous_snd).dist
        ((g.continuous.iterate n).comp continuous_fst)) continuous_const
  have hclosed (n : ℕ) : IsClosed (F n) :=
    (hc.inter (isClosed_le continuous_const (continuous_snd.dist continuous_fst))).inter
      (isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_le
        (((g.symm.continuous.iterate k).comp continuous_snd).dist
          ((g.symm.continuous.iterate k).comp continuous_fst)) continuous_const)
  have hd (n : ℕ) : F (n + 1) ⊆ F n := by
    intro p hp
    exact ⟨hp.1, mem_iInter₂.mpr fun k hk =>
      mem_iInter₂.mp hp.2 k (Nat.le.step hk)⟩
  have inv : LeftInverse (⇑g.symm) (⇑g) := g.left_inv
  have cancel (x : M) {k m : ℕ} (h : k ≤ m) : g.symm^[k] (g^[m] x) = g^[m-k] x := by
    rw [← Nat.add_sub_of_le h, iterate_add_apply, inv.iterate k, Nat.add_sub_cancel_left]
  by_contra! h
  have hn (n : ℕ) : (F n).Nonempty := by
    obtain ⟨m,hm,x,w,hw,hfar⟩ := h n
    refine ⟨(g^[m] x, g^[m] w), ⟨?_, hfar⟩, mem_iInter₂.mpr ?_⟩
    · intro i
      simpa only [iterate_add_apply] using hw (i + m)
    · intro k hk
      change dist (g.symm^[k] (g^[m] w)) (g.symm^[k] (g^[m] x)) ≤ B.γ
      rw [cancel w (hk.trans hm), cancel x (hk.trans hm)]
      exact hw _
  obtain ⟨⟨x,w⟩,hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    F hd hn (hclosed 0).isCompact hclosed
  have hall := mem_iInter.mp hp
  have hw : w ∈ orbitCore g B.γ x := (hall 0).1.1
  have hb (n : ℕ) : dist (g.symm^[n] w) (g.symm^[n] x) ≤ B.γ :=
    mem_iInter₂.mp (hall n).2 n le_rfl
  have ht : Tendsto (fun n : ℕ => B.τ ^ n * B.γ) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one B.τ_nonneg B.τ_lt).mul_const B.γ
  obtain ⟨m, hm⟩ := (ht.eventually (gt_mem_nhds hδ)).exists
  have hback : g^[m] w ∈ orbitCore g.symm B.γ (g^[m] x) := by
    intro k
    rcases le_total k m with hk | hk
    · rw [cancel w hk, cancel x hk]
      exact hw _
    · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [add_comm m i, iterate_add_apply, iterate_add_apply, inv.iterate m, inv.iterate m]
      exact hb _
  have hclose := B.unstable _ _ hback m
  rw [inv.iterate m, inv.iterate m] at hclose
  exact (not_lt.mpr (show δ ≤ dist w x from (hall 0).1.2))
    (lt_of_le_of_lt (hclose.trans (mul_le_mul_of_nonneg_left (hw m)
      (pow_nonneg B.τ_nonneg m))) hm)

/-- Each point in a forward orbit core lies in the stable set of its center. -/
theorem core_asymptotic (B : OrbitBrackets g S o incl) (x w : M)
    (hw : w ∈ orbitCore g B.γ x) : Asymptotic g w x := by
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  obtain ⟨i,hi⟩ := B.core_decay hδ
  filter_upwards [eventually_ge_atTop i] with j hj
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  exact hi j hj _ _ hw

end OneSided.OrbitBrackets
