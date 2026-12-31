module

public import OneSided.VectorModelNilpotent
public import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Central quotients in exponential coordinates

The upper central series is linear in logarithmic coordinates. In each
successive quotient a central factor multiplies by addition, as follows
by the dyadic product limit. These coordinates allow finite averaging
of extension defects.
-/

@[expose] public section
noncomputable section
namespace OneSided.LogCoordinates.GroupChart
open Function Filter Topology Subgroup commutatorElement

variable {G W : Type*} [Group G] [TopologicalSpace G] [NormedAddCommGroup W]
    [NormedSpace ℝ W] (P : GroupChart W G)

abbrev centerStep (G : Type*) [Group G] (n : ℕ) := upperCentralSeries G n
abbrev cp (G : Type*) [Group G] (n : ℕ) := QuotientGroup.mk' (centerStep G n)

theorem exp_pow (n : ℕ) (x : W) : P.Exp ((n : ℝ) • x) = P.Exp x ^ n := by
  induction n with
  | zero => simp [P.zero]
  | succ n ih => rw [Nat.cast_succ, P.line, one_smul, ih, pow_succ]

omit [TopologicalSpace G] in
theorem cp_central {n : ℕ} {x : G} :
    x ∈ centerStep G (n+1) ↔ ∀ g, Commute (cp G n x) (cp G n g) := by
  rw [mem_upperCentralSeries_succ_iff]
  apply forall_congr'
  intro g
  rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
  exact (QuotientGroup.eq_one_iff _).symm

variable [FiniteDimensional ℝ W]

def centralSpace : ℕ → Submodule ℝ W
  | 0 => ⊥
  | n+1 => ⨅ g : G, (centralSpace n).comap
    ((P.conjugate g).toLinearMap - LinearMap.id)

variable (n : ℕ)

/-- Equality of two cosets is a linear congruence. -/
def LinearCosets : Prop := ∀ x y, cp G n (P.Exp x) = cp G n (P.Exp y) ↔
  x - y ∈ P.centralSpace n

omit [FiniteDimensional ℝ W] in
theorem central_mem_of_linear (h : P.LinearCosets n) (x : W) :
    P.Exp x ∈ centerStep G (n+1) ↔ x ∈ P.centralSpace (n+1) := by
  rw [cp_central, centralSpace, Submodule.mem_iInf]
  apply forall_congr'
  intro g
  change _ ↔ P.conjugate g x - x ∈ P.centralSpace n
  rw [← h, P.exp_conjugate, map_mul, map_mul, map_inv, mul_inv_eq_iff_eq_mul, eq_comm]
  rfl

theorem central_add (h : P.LinearCosets n) (x y : W) (hy : y ∈ P.centralSpace (n+1)) :
    cp G n (P.Exp (x+y)) = cp G n (P.Exp x * P.Exp y) := by
  let m := law P.Exp
  let z := P.Exp.symm (P.Exp x * P.Exp y)
  let w (k : ℕ) := (2 : ℝ)^k • m (((2 : ℝ)⁻¹)^k • x, ((2 : ℝ)⁻¹)^k • y)
  have hw := dyadic_product m (P.smooth.differentiable one_ne_zero _) P.id_right P.id_left x y
  have he (k : ℕ) : cp G n (P.Exp (w k)) = cp G n (P.Exp z) := by
    let t := ((2 : ℝ)⁻¹)^k
    have hc := (cp_central.mp ((P.central_mem_of_linear n h _).mpr
      ((P.centralSpace (n+1)).smul_mem t hy)) (P.Exp (t • x))).symm
    have ep (u : W) : (P.Exp (t • u))^(2^k : ℕ) = P.Exp u := by
      rw [← P.exp_pow, Nat.cast_pow, Nat.cast_ofNat, smul_smul, show t = ((2 : ℝ)^k)⁻¹ by
        simp only [t, inv_pow], mul_inv_cancel₀ (pow_ne_zero k two_ne_zero), one_smul]
    change cp G n (P.Exp ((2 : ℝ)^k • law P.Exp (t • x, t • y))) = _
    rw [show (2 : ℝ)^k = ((2^k : ℕ) : ℝ) by simp, P.exp_pow, exp_law, map_pow, map_mul,
      hc.mul_pow, ← map_pow (cp G n), ← map_pow (cp G n), ep, ep, ← map_mul (cp G n)]
    simp [z]
  have hz : x+y-z ∈ P.centralSpace n :=
    (P.centralSpace n).isClosed_of_finiteDimensional.mem_of_tendsto (hw.sub_const z)
      (Eventually.of_forall fun k => (h _ _).mp (he k))
  simpa only [z, Homeomorph.apply_symm_apply] using (h _ _).mpr hz

theorem linearCosets : P.LinearCosets n := by
  induction n with
  | zero =>
    intro x y
    change ((P.Exp x : G ⧸ centerStep G 0) = ↑(P.Exp y)) ↔ _
    rw [QuotientGroup.eq, centralSpace, Submodule.mem_bot, sub_eq_zero]
    change (P.Exp x)⁻¹ * P.Exp y ∈ (⊥ : Subgroup G) ↔ _
    rw [Subgroup.mem_bot, inv_mul_eq_one, P.Exp.injective.eq_iff]
  | succ n ih =>
    have add (x z : W) (hz : z ∈ P.centralSpace (n+1)) :
        cp G (n+1) (P.Exp (x+z)) = cp G (n+1) (P.Exp x) := by
      have he : cp G (n+1) (P.Exp (x+z)) = cp G (n+1) (P.Exp x * P.Exp z) :=
        QuotientGroup.eq.mpr (upperCentralSeries_mono G (Nat.le_succ n)
          (QuotientGroup.eq.mp (P.central_add n ih x z hz)))
      have hz' : cp G (n+1) (P.Exp z) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr ((P.central_mem_of_linear n ih z).mpr hz)
      rw [he, map_mul, hz', mul_one]
    intro x y
    constructor
    · intro hxy
      let z := P.Exp.symm ((P.Exp y)⁻¹ * P.Exp x)
      have hz : z ∈ P.centralSpace (n+1) := by
        rw [← P.central_mem_of_linear n ih, show P.Exp z = _ from P.Exp.apply_symm_apply _]
        exact QuotientGroup.eq.mp hxy.symm
      have he : x - (y+z) ∈ P.centralSpace n := by
        apply (ih _ _).mp
        rw [P.central_add n ih y z hz, show P.Exp z = _ from P.Exp.apply_symm_apply _,
          mul_inv_cancel_left]
      have hle : P.centralSpace n ≤ P.centralSpace (n+1) := by
        intro v hv
        rw [← P.central_mem_of_linear n ih]
        apply upperCentralSeries_mono G (Nat.le_succ _)
        apply (QuotientGroup.eq_one_iff _).mp
        have e := (ih v 0).mpr (by simpa using hv)
        rwa [P.zero, map_one] at e
      rw [show x-y = x-(y+z)+z by abel]
      exact (P.centralSpace _).add_mem (hle he) hz
    · intro h
      simpa only [add_sub_cancel] using add y (x-y) h

theorem mem_centerStep (x : W) : P.Exp x ∈ centerStep G n ↔ x ∈ P.centralSpace n := by
  rw [← QuotientGroup.eq_one_iff]
  have h := P.linearCosets n x 0
  rw [P.zero, map_one, sub_zero] at h
  exact h

end OneSided.LogCoordinates.GroupChart
