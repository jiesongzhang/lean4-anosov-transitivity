module

public import OneSided.VectorModelCharacter
public import Mathlib.Algebra.Lie.Nilpotent
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Smooth exponential coordinates and the bracket at the origin

We only require the line law, continuously differentiable multiplication
in exponential coordinates, and the mixed derivative defining the
infinitesimal adjoint action at the identity. Conjugation by a fixed
element preserves squares. This extends the infinitesimal identity from
the origin to each logarithmic vector. The character argument then proves
additivity modulo the derived algebra, without a BCH formula.
-/

@[expose] public section

noncomputable section
namespace OneSided
open Filter Topology

namespace LogCoordinates

/-- The derivative at the origin determines the value at one for a
function homogeneous under doubling. -/
theorem value_one_of_doubling {f : ℝ → ℝ} (h : ∀ s, f (s + s) = f s + f s)
    {a : ℝ} (ha : HasDerivAt f a 0) : f 1 = a := by
  have h0 : f 0 = 0 := by
    have hz := h 0
    rw [zero_add] at hz
    linarith
  let r : ℝ := 2⁻¹
  have hr : 0 < r := by norm_num [r]
  have hs (n : ℕ) : f (r ^ n) = r ^ n * f 1 := by
    induction n with
    | zero => rw [pow_zero, one_mul]
    | succ n ih =>
      have h' := h (r ^ (n + 1))
      rw [← two_mul, pow_succ', ← mul_assoc, show 2 * r = 1 by norm_num [r], one_mul, ih] at h'
      rw [pow_succ', mul_assoc]
      rw [show r = 2⁻¹ by rfl] at h' ⊢
      linarith
  have ht : Tendsto (fun n : ℕ => r ^ n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_lt_one hr.le (by norm_num [r]),
      Eventually.of_forall fun n => pow_pos hr n⟩
  have hlim := ha.tendsto_slope_zero_right.comp ht
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) hlim
  exact Eventually.of_forall fun n => by
    simp only [Function.comp_apply, zero_add, h0, sub_zero, hs, smul_eq_mul,
      inv_mul_cancel_left₀ (pow_ne_zero n hr.ne')]

end LogCoordinates

variable {G L : Type*} [Group G] [TopologicalSpace G] [LieRing L] [LieAlgebra ℝ L]
    [TopologicalSpace L]

/-- The conjugation orbit written in the logarithm chart. -/
def logConjugation (log : G ≃ₜ L) (X : L) (y : G) (t : ℝ) : L :=
  log (log.symm (t • X) * y * (log.symm (t • X))⁻¹)

/-- Multiplication transported to ordinary coordinates. -/
def logProduct {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (log : G ≃ₜ L) (e : L ≃L[ℝ] W) (z : W × W) : W :=
  e (log (log.symm (e.symm z.1) * log.symm (e.symm z.2)))

variable [IsTopologicalAddGroup L] [ContinuousSMul ℝ L] [T2Space L] [FiniteDimensional ℝ L]

/-- The exponential chart data before any spectral conclusion. The mixed
derivative is taken at t = s = 0 and is tested by all real linear forms. -/
structure ExponentialChart (G L : Type*) [Group G] [TopologicalSpace G]
    [LieRing L] [LieAlgebra ℝ L] [TopologicalSpace L] [IsTopologicalAddGroup L]
    [ContinuousSMul ℝ L] [T2Space L] [FiniteDimensional ℝ L] where
  log : G ≃ₜ L
  line : ∀ X (s t : ℝ), log.symm ((s + t) • X) = log.symm (s • X) * log.symm (t • X)
  smooth : ContDiff ℝ 1 (logProduct log (Module.finBasis ℝ L).equivFunL)
  mixed : ∀ X Y (p : L →ₗ[ℝ] ℝ), HasDerivAt
    (fun s : ℝ => deriv (fun t => p (logConjugation log X (log.symm (s • Y)) t)) 0)
    (p ⁅X, Y⁆) 0

namespace ExponentialChart
open LogCoordinates

variable (D : ExponentialChart G L)

@[simp] theorem exp_zero : D.log.symm 0 = 1 := by
  have h := D.line 0 0 0
  simp only [smul_zero] at h
  exact mul_right_cancel (h.symm.trans (one_mul _).symm)

@[simp] theorem log_one : D.log 1 = 0 := by
  rw [← D.exp_zero, Homeomorph.apply_symm_apply]

theorem exp_neg (X : L) : D.log.symm (-X) = (D.log.symm X)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  simpa only [add_neg_cancel, zero_smul, one_smul, neg_smul, D.exp_zero] using
    (D.line X 1 (-1)).symm

theorem exp_double (X : L) : D.log.symm (X + X) = D.log.symm X * D.log.symm X := by
  simpa only [add_smul, one_smul] using D.line X 1 1

theorem log_square (x : G) : D.log (x * x) = D.log x + D.log x := by
  apply D.log.symm.injective
  rw [D.exp_double, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]

/-- Continuous differentiability of multiplication gives differentiability
of scalar conjugation orbits. -/
theorem conjugation_differentiable (X : L) (y : G) (p : L →ₗ[ℝ] ℝ) :
    Differentiable ℝ (fun t => p (logConjugation D.log X y t)) := by
  let e := (Module.finBasis ℝ L).equivFunL
  let m := logProduct D.log e
  let P := p.toContinuousLinearMap.comp e.symm.toContinuousLinearMap
  have hm : Differentiable ℝ m := D.smooth.differentiable one_ne_zero
  have hX : Differentiable ℝ (fun t : ℝ => t • e X) := by fun_prop
  have h1 := hm.comp (hX.prodMk (differentiable_const (e (D.log y))))
  have h2 := P.differentiable.comp (hm.comp (h1.prodMk hX.neg))
  simpa only [P, m, logProduct, Function.comp_def, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', ContinuousLinearEquiv.coe_coe, Pi.neg_apply,
    ContinuousLinearEquiv.symm_apply_apply, map_smul, map_neg,
    Homeomorph.symm_apply_apply, D.exp_neg, logConjugation] using h2

/-- A mixed derivative at the origin determines the velocity of
conjugation of each individual group element at time zero. -/
theorem conjugation_deriv_zero (X : L) (y : G) (p : L →ₗ[ℝ] ℝ) :
    HasDerivAt (fun t => p (logConjugation D.log X y t)) (p ⁅X, D.log y⁆) 0 := by
  let f (s t : ℝ) := p (logConjugation D.log X (D.log.symm (s • D.log y)) t)
  have h (s : ℝ) : f (s + s) = f s + f s := by
    funext t
    have he (g z : G) : g * (z * z) * g⁻¹ = (g * z * g⁻¹) * (g * z * g⁻¹) := by
      simp [mul_assoc]
    simp only [f, logConjugation, D.line, he, D.log_square, map_add, Pi.add_apply]
  have hd (s : ℝ) : deriv (f (s + s)) 0 = deriv (f s) 0 + deriv (f s) 0 := by
    have hf : DifferentiableAt ℝ (f s) 0 := D.conjugation_differentiable X _ p _
    rw [h s, deriv_add hf hf]
  have h1 := value_one_of_doubling hd (D.mixed X (D.log y) p)
  simpa only [f, one_smul, Homeomorph.symm_apply_apply] using
    (show HasDerivAt (f 1) (p ⁅X, D.log y⁆) 0 from
      h1 ▸ (D.conjugation_differentiable X (D.log.symm ((1 : ℝ) • D.log y)) p 0).hasDerivAt)

/-- The one-parameter law moves the derivative computation to any time. -/
theorem conjugation_deriv (X : L) (y : G) (p : L →ₗ[ℝ] ℝ) (s : ℝ) :
    HasDerivAt (fun t => p (logConjugation D.log X y t))
      (p ⁅X, logConjugation D.log X y s⁆) s := by
  apply deriv_at_of_shift
  apply (D.conjugation_deriv_zero X (D.log.symm (s • X) * y * (D.log.symm (s • X))⁻¹)
    p).congr_of_eventuallyEq
  exact Eventually.of_forall fun t => by
    simp only [logConjugation, add_comm s t, D.line, mul_inv_rev, mul_assoc]

/-- A bracket-annihilating functional is constant on conjugacy classes. -/
theorem character_conjugation (p : L →ₗ[ℝ] ℝ) (hp : ∀ X Y : L, p ⁅X, Y⁆ = 0)
    (x y : G) : p (D.log (x * y * x⁻¹)) = p (D.log y) := by
  have h (s : ℝ) : HasDerivAt (fun t => p (logConjugation D.log (D.log x) y t)) 0 s :=
    (hp _ _) ▸ D.conjugation_deriv (D.log x) y p s
  simpa only [logConjugation, zero_smul, one_smul, D.exp_zero, Homeomorph.symm_apply_apply,
    one_mul, inv_one, mul_one, add_zero] using affine_increment h

/-- From conjugation invariance to additivity by the diagonal derivative
argument in ordinary Euclidean coordinates. -/
theorem character_product (p : L →ₗ[ℝ] ℝ) (hp : ∀ X Y : L, p ⁅X, Y⁆ = 0)
    (x y : G) : p (D.log (x * y)) = p (D.log x) + p (D.log y) := by
  let e := (Module.finBasis ℝ L).equivFunL
  let m := logProduct D.log e
  let q := p.toContinuousLinearMap.comp e.symm.toContinuousLinearMap
  have hs (g h : G) : p (D.log (g * h)) = p (D.log (h * g)) := by
    simpa only [← mul_assoc, mul_inv_cancel_right] using D.character_conjugation p hp g (h * g)
  have hq := character_of_symmetric m D.smooth
    (by intros; simp [m, logProduct, mul_assoc])
    (by intros; simp [m, logProduct, D.exp_zero])
    (by intros; simp [m, logProduct, D.exp_zero])
    (by intros; simp [m, logProduct, ← D.line]) q
    (by intros; simp only [q, m, logProduct, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap', ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.symm_apply_apply]; exact hs _ _)
    (e (D.log x)) (e (D.log y))
  simpa only [q, m, logProduct, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply, Homeomorph.symm_apply_apply] using hq

/-- The additive law modulo the derived algebra is proved from the chart,
without a precomputed multiplication formula. -/
theorem mul_mod_derived (x y : G) : D.log (x * y) - D.log x - D.log y ∈
    LieModule.lowerCentralSeries ℝ L L 1 := by
  let I := LieModule.lowerCentralSeries ℝ L L 1
  change _ ∈ I.toSubmodule
  by_contra h
  obtain ⟨p, hp, hk⟩ := Submodule.exists_le_ker_of_notMem h
  have hbr (X Y : L) : p ⁅X, Y⁆ = 0 := by
    apply hk
    change ⁅X, Y⁆ ∈ LieModule.lowerCentralSeries ℝ L L (0 + 1)
    rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
  apply hp
  rw [map_sub, map_sub, D.character_product p hbr, add_sub_cancel_left, sub_self]

end ExponentialChart
end OneSided
