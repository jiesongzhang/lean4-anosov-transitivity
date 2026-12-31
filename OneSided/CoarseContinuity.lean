module

public import OneSided.OrbitMatching

/-!
# Continuity recovered from bounded orbits

Every convergent sequence in the domain has bounded images near its
limit. Any two putative limits in the range remain at a uniformly
bounded distance at every time, hence must agree.
-/

@[expose] public section
open Function Filter Metric Topology
namespace OneSided

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {F : X ≃ₜ X} {L : Y ≃ₜ Y} {H : X → Y}

theorem bounded_continuous [ProperSpace Y] (h : Semiconj H F L) (ex : BoundedExpansive L)
    (hb : ∃ C : ℝ, ∀ x z : X, dist x z ≤ 1 → dist (H x) (H z) ≤ C) :
    Continuous H := by
  obtain ⟨C,hC⟩ := hb
  rw [continuous_iff_seqContinuous]
  intro u x hu
  apply tendsto_of_subseq_tendsto
  intro s hs
  have ht := hu.comp hs
  have he : ∀ᶠ k in atTop, H ((u ∘ s) k) ∈ closedBall (H x) C := by
    filter_upwards [ht (ball_mem_nhds x zero_lt_one)] with k hk
    exact mem_closedBall.mpr (hC _ _ (mem_ball.mp hk).le)
  obtain ⟨y,_,v,hv,hy⟩ := (isCompact_closedBall (H x) C).tendsto_subseq'
    (x := H ∘ u ∘ s) he.frequently
  refine ⟨v,?_⟩
  have heq : y = H x := by
    apply ex
    refine ⟨C,fun n => ?_⟩
    have hu' := ((F^n).continuous.tendsto x).comp (ht.comp hv.tendsto_atTop)
    have hy' := ((L^n).continuous.tendsto y).comp hy
    apply le_of_tendsto (hy'.dist (tendsto_const_nhds (x := (L^n) (H x))))
    filter_upwards [hu' (ball_mem_nhds _ zero_lt_one)] with k hk
    simpa only [comp_apply,matched_iterates h] using hC _ _ (mem_ball.mp hk).le
  rwa [heq] at hy

/-- No compactification of either universal cover is needed. -/
theorem closed_coarse_range [ProperSpace X] (hc : Continuous H)
    (hb : ∀ D : ℝ, ∃ C : ℝ, ∀ x z : X, dist (H x) (H z) ≤ D → dist x z ≤ C) :
    IsClosed (Set.range H) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u y hm hu
  choose w hw using hm
  obtain ⟨C,hC⟩ := hb (1 + dist y (u 0))
  have he : ∀ᶠ k in atTop, w k ∈ closedBall (w 0) C := by
    filter_upwards [hu (ball_mem_nhds y zero_lt_one)] with k hk
    apply mem_closedBall.mpr
    apply hC
    rw [hw,hw]
    exact (dist_triangle _ y _).trans (add_le_add (mem_ball.mp hk).le le_rfl)
  obtain ⟨x,_,v,hv,hx⟩ := (isCompact_closedBall _ _).tendsto_subseq' he.frequently
  refine ⟨x,tendsto_nhds_unique ((hc.tendsto x).comp hx) ?_⟩
  simpa only [comp_def,hw] using hu.comp hv.tendsto_atTop

end OneSided
