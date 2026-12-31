module

public import OneSided.VectorModelLength

/-!
# Topological compatibility of the broken-arc metric

The upper bound is given by one exponential arc. The local lower bound
controls logarithmic coordinates in a metric ball, giving continuity in
both directions and compactness of small closed balls.
-/

@[expose] public section
noncomputable section

namespace OneSided.LogCoordinates
open Set Filter Metric Topology

variable {W S : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [Group S] [TopologicalSpace S]

/-- The properties used to metrize a subgroup in exponential coordinates. -/
structure GroupChart (W S : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [Group S] [TopologicalSpace S] where
  Exp : W ≃ₜ S
  zero : Exp 0 = 1
  line : ∀ v (s t : ℝ), Exp ((s+t) • v) = Exp (s • v) * Exp (t • v)
  smooth : ContDiff ℝ 1 (law Exp)

namespace GroupChart
variable (P : GroupChart W S)

@[simp] theorem log_one : P.Exp.symm 1 = 0 := P.Exp.symm_apply_eq.mpr P.zero.symm

theorem neg (x : W) : P.Exp (-x) = (P.Exp x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  simpa only [one_smul, neg_smul, add_neg_cancel, zero_smul, P.zero] using
    (P.line x 1 (-1)).symm

theorem self (x : S) : lengthDist P.Exp x x = 0 := by
  refine le_antisymm ?_ (lengthDist_nonneg _ _ _)
  simpa only [inv_mul_cancel, P.log_one, norm_zero] using lengthDist_upper P.Exp x x

variable [FiniteDimensional ℝ W]

theorem coord_control :
    ∃ r : ℝ, 0 < r ∧ ∀ (x y : S), lengthDist P.Exp x y ≤ r →
      ‖P.Exp.symm (x⁻¹*y)‖ ≤ 1 := by
  obtain ⟨K, hK, h⟩ := lengthDist_lower P.Exp P.zero P.smooth
  have hk := zero_lt_one.trans_le hK
  refine ⟨(1/2)/K, by positivity, fun x y hxy => ?_⟩
  have ht := (h x y).trans ((le_div_iff₀' hk).mp hxy)
  exact ((min_le_iff.mp ht).resolve_left (by norm_num)).trans (by norm_num)

theorem separates (x y : S) (h : lengthDist P.Exp x y = 0) : x = y := by
  obtain ⟨K, _, hk⟩ := lengthDist_lower P.Exp P.zero P.smooth
  have he := hk x y
  rw [h, mul_zero] at he
  have hv := norm_le_zero_iff.mp ((min_le_iff.mp he).resolve_left one_pos.not_ge)
  rw [← P.log_one, P.Exp.symm.injective.eq_iff, inv_mul_eq_one] at hv
  exact hv

variable [ContinuousMul S]

theorem topology (s : Set S) :
    IsOpen s ↔ ∀ x ∈ s, ∃ ε > 0, ∀ y, lengthDist P.Exp x y < ε → y ∈ s := by
  rw [isOpen_iff_mem_nhds]
  refine forall_congr' fun x => forall_congr' fun hx => ?_
  constructor
  · intro hs
    have hx0 : (fun w => x * P.Exp w) ⁻¹' s ∈ 𝓝 0 :=
      (continuous_const.mul P.Exp.continuous).continuousAt.preimage_mem_nhds
        (by simpa only [Pi.mul_apply, P.zero, mul_one] using hs)
    obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hx0
    obtain ⟨K, hK, h⟩ := lengthDist_lower P.Exp P.zero P.smooth
    have hk := zero_lt_one.trans_le hK
    refine ⟨min 1 δ / K, by positivity, fun y hy => ?_⟩
    have he := (h x y).trans_lt ((lt_div_iff₀' hk).mp hy)
    have hn : ‖P.Exp.symm (x⁻¹*y)‖ < δ :=
      ((min_lt_iff.mp he).resolve_left (not_lt.mpr (min_le_left _ _))).trans_le (min_le_right _ _)
    have hy' := hball (show P.Exp.symm (x⁻¹*y) ∈ ball (0 : W) δ by
      rwa [mem_ball, dist_zero_right])
    simpa using hy'
  · rintro ⟨ε,hε,h⟩
    have hw : Continuous (fun y => P.Exp.symm (x⁻¹*y)) :=
      P.Exp.symm.continuous.comp (continuous_const.mul continuous_id)
    have hn : ∀ᶠ y in 𝓝 x, ‖P.Exp.symm (x⁻¹*y)‖ < ε :=
      (hw.norm.tendsto _).eventually_lt_const (by simpa using hε)
    exact hn.mono fun y hy => h y ((lengthDist_upper _ _ _).trans_lt hy)

/-- The compatible metric from broken exponential arcs. -/
@[instance_reducible] def metric : MetricSpace S :=
  MetricSpace.ofDistTopology (lengthDist P.Exp) P.self (lengthDist_comm P.Exp P.neg)
    (lengthDist_triangle P.Exp) P.topology P.separates

theorem left_invariant : letI := P.metric; IsIsometricSMul S S :=
  let _ := P.metric
  ⟨fun g => Isometry.of_dist_eq (lengthDist_mul P.Exp g)⟩

theorem small_ball : letI := P.metric; ∃ r : ℝ, 0 < r ∧ IsCompact (closedBall (1 : S) r) := by
  let _ := P.metric
  obtain ⟨r,hr,h⟩ := P.coord_control
  refine ⟨r, hr, ((isCompact_closedBall (0 : W) 1).image P.Exp.continuous).of_isClosed_subset
    isClosed_closedBall ?_⟩
  intro y hy
  refine ⟨P.Exp.symm y, ?_, P.Exp.apply_symm_apply _⟩
  rw [mem_closedBall, dist_zero_right]
  have ht : lengthDist P.Exp 1 y ≤ r := (dist_comm _ _).le.trans (mem_closedBall.mp hy)
  simpa using h 1 y ht

end GroupChart
end OneSided.LogCoordinates
