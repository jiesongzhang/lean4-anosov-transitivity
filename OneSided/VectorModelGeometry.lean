module

public import OneSided.VectorModelMetric
public import OneSided.VectorModelSegments

/-!
# Proper geodesic geometry of the stable group

The one-parameter identity parametrizes every broken-arc competitor by
Lipschitz paths in the resulting metric. Compactness improves these
arbitrarily good approximations to minimizing segments.
-/

@[expose] public section
noncomputable section

namespace OneSided
open Function Metric Set unitInterval

namespace LogCoordinates.GroupChart

variable {S : Type} [Group S] [TopologicalSpace S] [ContinuousMul S]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (P : GroupChart W S)

theorem broken_path {x y : S} {r : ℝ} (h : Broken P.Exp x y r) :
    letI := P.metric
    Reach (Homeomorph.refl S) 1 r x y := by
  let _ := P.metric
  induction h with
  | line x v =>
    let c (t : I) := x * P.Exp ((t : ℝ) • v)
    refine ⟨c, ?_, ?_, ?_⟩
    · change x * P.Exp ((0 : ℝ) • v) = x
      rw [zero_smul, P.zero, mul_one]
    · change x * P.Exp ((1 : ℝ) • v) = x * P.Exp v
      rw [one_smul]
    intro n s t
    change dist (id^[n] (c s)) (id^[n] (c t)) ≤ _
    rw [iterate_id, one_pow, one_mul]
    have he : c t = c s * P.Exp (((t : ℝ) - s) • v) := by
      unfold c
      rw [mul_assoc, ← P.line, add_sub_cancel]
    change lengthDist P.Exp (c s) (c t) ≤ _
    rw [he]
    apply (lengthDist_le P.Exp (Broken.line _ _)).trans
    rw [norm_smul, Real.norm_eq_abs, abs_sub_comm, mul_comm]
    exact le_rfl
  | join a b ih ik => exact ih.join ik zero_le_one a.nonneg b.nonneg

theorem almost : letI := P.metric; AlmostLength S := by
  let _ := P.metric
  intro x y r h
  obtain ⟨t,ht,hr⟩ := exists_lt_of_csInf_lt
    (show {t | Broken P.Exp x y t}.Nonempty from ⟨_, one_step P.Exp x y⟩) h
  exact (P.broken_path ht).mono zero_le_one hr.le

theorem proper : letI := P.metric; ProperSpace S := by
  let _ := P.metric
  have : IsIsometricSMul S S := P.left_invariant
  exact P.almost.proper P.small_ball

theorem segments : letI := P.metric; HasSegments S := by
  let _ := P.metric
  have : ProperSpace S := P.proper
  exact P.almost.segments

end LogCoordinates.GroupChart

namespace ExponentialChart.Slice

variable {G L S : Type*} [Group G] [TopologicalSpace G] [LieRing L] [LieAlgebra ℝ L]
    [TopologicalSpace L] [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L]
    [FiniteDimensional ℝ L] [Group S] [TopologicalSpace S] {E : ExponentialChart G L}
    {i : S →* G} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (P : E.Slice i W)

/-- A compatible metrization needs only the line law and C¹ multiplication. -/
def groupChart : LogCoordinates.GroupChart W S where
  Exp := P.Exp
  zero := P.exp_zero
  line := by
    intro v s t
    apply P.inj
    rw [map_mul i, ← P.exp_j, ← P.exp_j, ← P.exp_j, map_smul P.j,
      map_smul P.j, map_smul P.j, E.line]
  smooth := P.smooth

end ExponentialChart.Slice
end OneSided
