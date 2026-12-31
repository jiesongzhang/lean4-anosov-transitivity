module

public import OneSided.VectorModelSubgroup
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Topology.MetricSpace.IsometricSMul

/-!
# A left-invariant length metric from exponential coordinates

Take the infimum of lengths of broken exponential arcs. A truncated norm
of the logarithm is Lipschitz along each arc, because multiplication has
bounded derivative on the compact coordinate unit ball. This gives a
local lower bound on the infimum and recovers the original topology.
-/

@[expose] public section
noncomputable section

namespace OneSided.LogCoordinates
open Set Filter Metric Topology

variable {W S : Type*} [NormedAddCommGroup W] [Group S] [TopologicalSpace S]
    (Exp : W ≃ₜ S)

/-- Lengths of finite concatenations of straight exponential arcs. -/
inductive Broken : S → S → ℝ → Prop
  | line (x : S) (v : W) : Broken x (x * Exp v) ‖v‖
  | join {x y z : S} {r t : ℝ} :
      Broken x y r → Broken y z t → Broken x z (r + t)

namespace Broken
variable {Exp} {x y : S} {r : ℝ}

theorem nonneg (h : Broken Exp x y r) : 0 ≤ r := by
  induction h with
  | line => exact norm_nonneg _
  | join _ _ ih ik => exact add_nonneg ih ik

theorem translate (h : Broken Exp x y r) (g : S) : Broken Exp (g*x) (g*y) r := by
  induction h with
  | line x v => rw [← mul_assoc]; exact line _ _
  | join _ _ ih ik => exact ih.join ik

theorem symm (h : Broken Exp x y r) (hn : ∀ v, Exp (-v) = (Exp v)⁻¹) :
    Broken Exp y x r := by
  induction h with
  | line x v => simpa only [hn, norm_neg, mul_inv_cancel_right] using line (Exp := Exp) (x*Exp v) (-v)
  | join _ _ ih ik => rw [add_comm]; exact ik.join ih

end Broken

theorem one_step (x y : S) : Broken Exp x y ‖Exp.symm (x⁻¹*y)‖ := by
  simpa using Broken.line (Exp := Exp) x (Exp.symm (x⁻¹*y))

def lengthDist (x y : S) : ℝ := sInf {r | Broken Exp x y r}

theorem lengthDist_le {x y : S} {r : ℝ} (h : Broken Exp x y r) :
    lengthDist Exp x y ≤ r :=
  csInf_le ⟨0, fun _ hs => Broken.nonneg hs⟩ h

theorem le_lengthDist {x y : S} {a : ℝ} (h : ∀ r, Broken Exp x y r → a ≤ r) :
    a ≤ lengthDist Exp x y := le_csInf ⟨_, one_step Exp x y⟩ h

theorem lengthDist_nonneg (x y : S) : 0 ≤ lengthDist Exp x y :=
  le_lengthDist Exp fun _ h => h.nonneg

theorem lengthDist_upper (x y : S) : lengthDist Exp x y ≤ ‖Exp.symm (x⁻¹*y)‖ :=
  lengthDist_le Exp (one_step Exp x y)

theorem lengthDist_mul (g x y : S) : lengthDist Exp (g*x) (g*y) = lengthDist Exp x y := by
  apply le_antisymm
  · exact le_lengthDist Exp fun _ h => lengthDist_le Exp (h.translate g)
  · exact le_lengthDist Exp fun _ h => lengthDist_le Exp (by simpa using h.translate g⁻¹)

theorem lengthDist_comm (hn : ∀ v, Exp (-v) = (Exp v)⁻¹) (x y : S) :
    lengthDist Exp x y = lengthDist Exp y x :=
  le_antisymm (le_lengthDist Exp fun _ h => lengthDist_le Exp (h.symm hn))
    (le_lengthDist Exp fun _ h => lengthDist_le Exp (h.symm hn))

theorem lengthDist_triangle (x y z : S) :
    lengthDist Exp x z ≤ lengthDist Exp x y + lengthDist Exp y z := by
  rw [← sub_le_iff_le_add']
  apply le_lengthDist Exp
  intro r hr
  rw [sub_le_iff_le_add', add_comm, ← sub_le_iff_le_add']
  apply le_lengthDist Exp
  intro t ht
  rw [sub_le_iff_le_add', add_comm]
  exact lengthDist_le Exp (ht.join hr)

variable [NormedSpace ℝ W] [FiniteDimensional ℝ W]

theorem local_increment (h0 : Exp 0 = 1) (hm : ContDiff ℝ 1 (law Exp)) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (x : S) (v : W),
      min 1 ‖Exp.symm (x * Exp v)‖ ≤ min 1 ‖Exp.symm x‖ + K * ‖v‖ := by
  obtain ⟨k,hk⟩ := hm.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : W × W) 1) (isCompact_closedBall _ _)
  let K := max 1 (k : ℝ)
  have hK : 1 ≤ K := le_max_left _ _
  refine ⟨K, hK, fun x v => ?_⟩
  have hK' : 0 ≤ K := zero_le_one.trans hK
  by_cases hx : 1 ≤ ‖Exp.symm x‖
  · rw [min_eq_left hx]
    exact (min_le_left _ _).trans (le_add_of_nonneg_right (mul_nonneg hK' (norm_nonneg _)))
  rw [min_eq_right (le_of_not_ge hx)]
  by_cases hv : 1 ≤ ‖v‖
  · exact (min_le_left _ _).trans ((one_le_mul_of_one_le_of_one_le hK hv).trans
      (le_add_of_nonneg_left (norm_nonneg _)))
  have h (y : W) (hy : ‖y‖ ≤ 1) : (Exp.symm x,y) ∈ closedBall (0 : W × W) 1 := by
    rw [mem_closedBall, Prod.dist_eq]
    simpa only [Prod.fst_zero, Prod.snd_zero, dist_zero_right] using
      (max_le (le_of_not_ge hx) hy)
  have he := hk.dist_le_mul _ (h v (le_of_not_ge hv)) _ (h 0 (by simp))
  simp only [law, h0, Homeomorph.apply_symm_apply, mul_one, dist_prod_same_left, dist_zero_right] at he
  apply (min_le_right _ _).trans
  rw [← dist_zero_right (Exp.symm (x * Exp v)), ← dist_zero_right (Exp.symm x), add_comm]
  exact (dist_triangle _ (Exp.symm x) _).trans
    (add_le_add (he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))) le_rfl)

theorem lengthDist_lower (h0 : Exp 0 = 1) (hm : ContDiff ℝ 1 (law Exp)) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ x y, min 1 ‖Exp.symm (x⁻¹*y)‖ ≤ K * lengthDist Exp x y := by
  obtain ⟨K, hK, h⟩ := local_increment Exp h0 hm
  have ht {x y : S} {r : ℝ} (hb : Broken Exp x y r) :
      min 1 ‖Exp.symm y‖ ≤ min 1 ‖Exp.symm x‖ + K * r := by
    induction hb with
    | line x v => exact h x v
    | join _ _ ih ik => rw [mul_add, ← add_assoc]; exact ik.trans (add_le_add ih le_rfl)
  have hz : Exp.symm 1 = 0 := Exp.symm_apply_eq.mpr h0.symm
  have hK' : 0 < K := zero_lt_one.trans_le hK
  refine ⟨K, hK, fun x y => ?_⟩
  rw [← div_le_iff₀' hK']
  apply le_lengthDist Exp
  intro r hr
  rw [div_le_iff₀' hK']
  simpa only [inv_mul_cancel, hz, norm_zero, min_eq_right zero_le_one, zero_add]
    using ht (hr.translate x⁻¹)

end OneSided.LogCoordinates
