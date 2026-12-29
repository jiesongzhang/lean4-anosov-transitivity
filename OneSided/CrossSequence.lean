module

public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Trajectories for time-dependent cross maps

At step `n` the chart transition takes the incoming stable coordinate and
the outgoing unstable coordinate to the two remaining coordinates. A
uniform contraction of these cross maps is enough to solve all steps at
once. We use bounded metric factors, so closed coordinate disks suffice.

On a half-line only the first stable coordinate is prescribed. It controls
the distance at every later time. On the full line no boundary data are
needed.
-/

@[expose] public section

open BoundedContinuousFunction
open scoped NNReal

namespace OneSided

variable {S U : Type*} [MetricSpace S] [MetricSpace U] {q : ℝ≥0}

/-- A uniform bound at two consecutive times controls both outputs of a step. -/
private theorem cross_step_bound {F : S × U → S × U} (hF : LipschitzWith q F)
    {a b c d : S × U} {D : ℝ} (hac : dist a c ≤ D) (hbd : dist b d ≤ D) :
    dist (F (a.1, b.2)) (F (c.1, d.2)) ≤ q * D :=
  (hF.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
    (max_le (max_le_iff.mp hac).1 (max_le_iff.mp hbd).2) q.coe_nonneg)

private def boundedSeq {I X : Type*} [TopologicalSpace I] [DiscreteTopology I]
    [MetricSpace X] [BoundedSpace X] (f : I → X) : I →ᵇ X :=
  ⟨⟨f, continuous_of_discreteTopology⟩, Metric.isBounded_range_iff.mp (.all _)⟩

/-- Banach's theorem for a simultaneous update with a pointwise sup bound. -/
private theorem cross_solution {I X : Type*} [TopologicalSpace I] [DiscreteTopology I]
    [MetricSpace X] [BoundedSpace X] [CompleteSpace X] [Nonempty X]
    (T : (I → X) → I → X) (hq : q < 1)
    (hT : ∀ (p r : I → X) (D : ℝ), 0 ≤ D → (∀ n, dist (p n) (r n) ≤ D) →
      ∀ n, dist (T p n) (T r n) ≤ q * D) : ∃ p, ∀ n, T p n = p n := by
  let G (p : I →ᵇ X) := boundedSeq (T p)
  let : Nonempty (I →ᵇ X) := ⟨BoundedContinuousFunction.const I (Classical.choice ‹Nonempty X›)⟩
  have hg : ContractingWith q G := by
    refine ⟨hq, LipschitzWith.of_dist_le_mul fun p r => ?_⟩
    apply (BoundedContinuousFunction.dist_le (mul_nonneg q.coe_nonneg dist_nonneg)).mpr
    exact hT p r (dist p r) dist_nonneg (fun n => dist_coe_le_dist n)
  let p := hg.fixedPoint G
  exact ⟨p, fun n => congrArg (fun z : I →ᵇ X => z n) hg.fixedPoint_isFixedPt⟩

variable [BoundedSpace S] [BoundedSpace U]

/-- The initial stable coordinates control the entire forward trajectory. -/
theorem cross_compare (F : ℕ → S × U → S × U) (hq : q < 1)
    (hF : ∀ n, LipschitzWith q (F n)) (p r : ℕ → S × U)
    (hp : ∀ n, F n ((p n).1, (p (n+1)).2) = ((p (n+1)).1, (p n).2))
    (hr : ∀ n, F n ((r n).1, (r (n+1)).2) = ((r (n+1)).1, (r n).2))
    (n : ℕ) : dist (p n) (r n) ≤ dist (p 0).1 (r 0).1 := by
  let D := dist (boundedSeq p) (boundedSeq r)
  have hd (k : ℕ) : dist (p k) (r k) ≤ D :=
    dist_coe_le_dist (f := boundedSeq p) (g := boundedSeq r) k
  have step (k : ℕ) : dist (p (k+1)).1 (r (k+1)).1 ≤ q * D ∧
      dist (p k).2 (r k).2 ≤ q * D := by
    have h := cross_step_bound (hF k) (hd k) (hd (k+1))
    rw [hp, hr, Prod.dist_eq] at h
    exact max_le_iff.mp h
  apply (hd n).trans
  by_contra! h
  have hqD : q * D < D := mul_lt_of_lt_one_left (dist_nonneg.trans_lt h)
    (NNReal.coe_lt_one.mpr hq)
  suffices D ≤ max (dist (p 0).1 (r 0).1) (q * D) from (max_lt h hqD).not_ge this
  apply dist_le_iff_of_nonempty.mpr
  intro k
  change dist (p k) (r k) ≤ _
  rw [Prod.dist_eq]
  refine max_le ?_ ((step k).2.trans (le_max_right _ _))
  cases k with
  | zero => exact le_max_left _ _
  | succ k => exact (step k).1.trans (le_max_right _ _)

/-- The same comparison on each tail gives exponential decay at rate `q`. -/
theorem cross_compare_pow (F : ℕ → S × U → S × U) (hq : q < 1)
    (hF : ∀ n, LipschitzWith q (F n)) (p r : ℕ → S × U)
    (hp : ∀ n, F n ((p n).1, (p (n+1)).2) = ((p (n+1)).1, (p n).2))
    (hr : ∀ n, F n ((r n).1, (r (n+1)).2) = ((r (n+1)).1, (r n).2))
    (n : ℕ) : dist (p n) (r n) ≤ (q : ℝ)^n * dist (p 0).1 (r 0).1 := by
  have tail (k m : ℕ) : dist (p (k+m)) (r (k+m)) ≤ dist (p k).1 (r k).1 :=
    cross_compare (fun i => F (k+i)) hq (fun i => hF (k+i))
      (fun i => p (k+i)) (fun i => r (k+i)) (fun i => hp (k+i)) (fun i => hr (k+i)) m
  induction n with
  | zero =>
    rw [pow_zero, one_mul]
    exact tail 0 0
  | succ n ih =>
    have h := cross_step_bound (hF n) (tail n 0) (tail n 1)
    rw [Nat.add_zero, hp, hr, Prod.dist_eq] at h
    rw [pow_succ', mul_assoc]
    exact (tail (n+1) 0).trans ((max_le_iff.mp h).1.trans
      (mul_le_mul_of_nonneg_left (max_le_iff.mp ih).1 q.coe_nonneg))

/-- A two-sided approximate trajectory with defect at most `(1-q) a` lies
within `a` of every exact solution. In particular exact solutions are unique. -/
theorem cross_bound (F : ℤ → S × U → S × U) (hq : q < 1)
    (hF : ∀ n, LipschitzWith q (F n)) (p r : ℤ → S × U)
    (hp : ∀ n, F n ((p n).1, (p (n+1)).2) = ((p (n+1)).1, (p n).2))
    {a : ℝ} (hr : ∀ n, dist (F n ((r n).1, (r (n+1)).2)) ((r (n+1)).1, (r n).2) ≤
      (1 - (q : ℝ)) * a)
    (n : ℤ) : dist (p n) (r n) ≤ a := by
  let D := dist (boundedSeq p) (boundedSeq r)
  have hd (k : ℤ) : dist (p k) (r k) ≤ D :=
    dist_coe_le_dist (f := boundedSeq p) (g := boundedSeq r) k
  let C := q * D + (1 - (q : ℝ)) * a
  have step (k : ℤ) : dist (p (k+1)).1 (r (k+1)).1 ≤ C ∧ dist (p k).2 (r k).2 ≤ C := by
    have h := (dist_triangle _ _ _).trans
      (add_le_add (cross_step_bound (hF k) (hd k) (hd (k+1))) (hr k))
    rw [hp, Prod.dist_eq] at h
    exact max_le_iff.mp h
  have hDC : D ≤ C := by
    apply dist_le_iff_of_nonempty.mpr
    intro k
    have h := (step (k-1)).1
    rw [sub_add_cancel] at h
    exact max_le h (step k).2
  apply (hd n).trans
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr (NNReal.coe_lt_one.mpr hq))).mp
  rw [sub_mul, one_mul]
  exact sub_le_iff_le_add'.mpr hDC

variable [CompleteSpace S] [CompleteSpace U] [Nonempty U]

/-- Solve the forward cross equations with one prescribed initial coordinate. -/
theorem cross_half (F : ℕ → S × U → S × U) (hq : q < 1)
    (hF : ∀ n, LipschitzWith q (F n)) (s : S) :
    ∃ p : ℕ → S × U, (p 0).1 = s ∧
      ∀ n, F n ((p n).1, (p (n+1)).2) = ((p (n+1)).1, (p n).2) := by
  let : Nonempty S := ⟨s⟩
  let out (p : ℕ → S × U) (n : ℕ) := F n ((p n).1, (p (n+1)).2)
  let T (p : ℕ → S × U) (n : ℕ) : S × U :=
    (Nat.casesOn n s (fun k => (out p k).1), (out p n).2)
  have hT (p r : ℕ → S × U) (D : ℝ) (hD : 0 ≤ D) (hd : ∀ n, dist (p n) (r n) ≤ D)
      (n : ℕ) : dist (T p n) (T r n) ≤ q * D := by
    have ho (k : ℕ) : dist (out p k) (out r k) ≤ q * D :=
      cross_step_bound (hF k) (hd k) (hd (k+1))
    rw [Prod.dist_eq]
    refine max_le ?_ (max_le_iff.mp (ho n)).2
    cases n with
    | zero =>
      change dist s s ≤ _
      rw [dist_self]
      exact mul_nonneg q.coe_nonneg hD
    | succ k => exact (max_le_iff.mp (ho k)).1
  obtain ⟨p, hp⟩ := cross_solution T hq hT
  refine ⟨p, (congrArg Prod.fst (hp 0)).symm, fun n => ?_⟩
  have hs := congrArg Prod.fst (hp (n+1))
  have hu := congrArg Prod.snd (hp n)
  exact Prod.ext hs hu

/-- Solve the cross equations at every integer time, without a boundary condition. -/
theorem cross_full [Nonempty S] (F : ℤ → S × U → S × U) (hq : q < 1)
    (hF : ∀ n, LipschitzWith q (F n)) :
    ∃ p : ℤ → S × U,
      ∀ n, F n ((p n).1, (p (n+1)).2) = ((p (n+1)).1, (p n).2) := by
  let out (p : ℤ → S × U) (n : ℤ) := F n ((p n).1, (p (n+1)).2)
  let T (p : ℤ → S × U) (n : ℤ) : S × U := ((out p (n-1)).1, (out p n).2)
  have hT (p r : ℤ → S × U) (D : ℝ) (_ : 0 ≤ D) (hd : ∀ n, dist (p n) (r n) ≤ D)
      (n : ℤ) : dist (T p n) (T r n) ≤ q * D := by
    have ho (k : ℤ) : dist (out p k) (out r k) ≤ q * D :=
      cross_step_bound (hF k) (hd k) (hd (k+1))
    rw [Prod.dist_eq]
    exact max_le (max_le_iff.mp (ho (n-1))).1 (max_le_iff.mp (ho n)).2
  obtain ⟨p, hp⟩ := cross_solution T hq hT
  refine ⟨p, fun n => ?_⟩
  have hs := congrArg Prod.fst (hp (n+1))
  have hu := congrArg Prod.snd (hp n)
  change (out p (n+1-1)).1 = (p (n+1)).1 at hs
  rw [add_sub_cancel_right] at hs
  exact Prod.ext hs hu

end OneSided
