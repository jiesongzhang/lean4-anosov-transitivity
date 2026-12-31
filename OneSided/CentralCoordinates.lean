module

public import OneSided.VectorModelNilpotent
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Exponential coordinates on the upper central series

Induct on the upper central series. Scalar multiplication respects
cosets at one level, so conjugation shows that the next level is closed
under scalar multiplication. The dyadic product formula then proves the
addition rule modulo the preceding level, with only one summand central
there. No smooth structure on quotient groups is needed.
-/

@[expose] public section
noncomputable section
open Function Filter Topology Subgroup QuotientGroup commutatorElement
namespace OneSided.LogCoordinates.GroupChart

variable {G W : Type*} [Group G] [TopologicalSpace G] [NormedAddCommGroup W]
    [NormedSpace ℝ W] (P : GroupChart W G)

abbrev centralProj (G : Type*) [Group G] (n : ℕ) := mk' (upperCentralSeries G n)

omit [TopologicalSpace G] in
theorem central_characterization {x : G} {n : ℕ} :
    x ∈ upperCentralSeries G (n+1) ↔
      ∀ g, centralProj G n (g*x*g⁻¹) = centralProj G n x := by
  change x ∈ (upperCentralSeries G n).upperCentralSeriesStep ↔ _
  rw [upperCentralSeriesStep_eq_comap_center,Subgroup.mem_comap,Subgroup.mem_center_iff]
  constructor
  · intro h g
    rw [map_mul,map_mul,map_inv,mul_inv_eq_iff_eq_mul]
    exact h _
  · intro h z
    obtain ⟨g,rfl⟩ := mk'_surjective _ z
    have hh := h g
    rw [map_mul,map_mul,map_inv,mul_inv_eq_iff_eq_mul] at hh
    exact hh

omit [TopologicalSpace G] in
theorem central_commute {x : G} {n : ℕ} (hx : x ∈ upperCentralSeries G (n+1)) (y : G) :
    Commute (centralProj G n x) (centralProj G n y) := by
  have h := central_characterization.mp hx y
  rw [map_mul,map_mul,map_inv,mul_inv_eq_iff_eq_mul] at h
  exact h.symm

def Scales (n : ℕ) : Prop :=
  ∀ x y : W, centralProj G n (P.Exp x) = centralProj G n (P.Exp y) →
    ∀ t : ℝ, centralProj G n (P.Exp (t • x)) = centralProj G n (P.Exp (t • y))

theorem central_scale {n : ℕ} (h : P.Scales n) {x : W}
    (hx : P.Exp x ∈ upperCentralSeries G (n+1)) (t : ℝ) :
    P.Exp (t • x) ∈ upperCentralSeries G (n+1) := by
  apply central_characterization.mpr
  intro g
  rw [← P.exp_conjugate,map_smul]
  exact h _ _ (by rw [P.exp_conjugate]; exact central_characterization.mp hx g) _

theorem exp_dyadic (x : W) (j : ℕ) :
    P.Exp ((2 : ℝ)^j • x) = (P.Exp x)^(2^j : ℕ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',mul_smul,two_smul,P.double,ih,pow_succ,pow_mul,pow_two]

variable [IsTopologicalGroup G] [T2Space G]

theorem closed_central (n : ℕ) : IsClosed (upperCentralSeries G n : Set G) := by
  induction n with
  | zero => exact isClosed_singleton
  | succ n ih =>
    change IsClosed {x : G | ∀ y : G, ⁅x,y⁆ ∈ upperCentralSeries G n}
    rw [Set.ofPred_forall]
    exact isClosed_iInter (fun y => ih.preimage (show Continuous (fun x : G => ⁅x,y⁆) by
      simp only [commutatorElement_def]; fun_prop))

theorem central_add_of_scales {n : ℕ} (h : P.Scales n) (x y : W)
    (hx : P.Exp x ∈ upperCentralSeries G (n+1)) :
    centralProj G n (P.Exp (x+y)) = centralProj G n (P.Exp x * P.Exp y) := by
  let s := fun j : ℕ => ((2 : ℝ)⁻¹)^j
  let d := fun j : ℕ => (2 : ℝ)^j • law P.Exp (s j • x,s j • y)
  have ht : Tendsto d atTop (𝓝 (x+y)) := dyadic_product _ (P.smooth.differentiable
    one_ne_zero _) P.id_right P.id_left x y
  have hb (u : W) (j : ℕ) : P.Exp (s j • u)^(2^j : ℕ) = P.Exp u := by
    rw [← P.exp_dyadic,smul_smul]
    simp [s,inv_pow]
  have he (j : ℕ) : centralProj G n (P.Exp (d j)) = centralProj G n (P.Exp x * P.Exp y) := by
    have hc := central_commute (P.central_scale h hx (s j)) (P.Exp (s j • y))
    unfold d
    rw [P.exp_dyadic,law,Homeomorph.apply_symm_apply,map_pow,map_mul,hc.mul_pow,
      ← map_pow (centralProj G n),← map_pow (centralProj G n),hb,hb,map_mul]
  apply QuotientGroup.eq.mpr
  apply (closed_central n).mem_of_tendsto
    (((P.Exp.continuous.tendsto _).comp ht).inv.mul (tendsto_const_nhds (x := P.Exp x * P.Exp y)))
  exact Eventually.of_forall (fun j => QuotientGroup.eq.mp (he j))

theorem scales (n : ℕ) : P.Scales n := by
  induction n with
  | zero =>
    intro x y he t
    have h : (P.Exp x)⁻¹ * P.Exp y ∈ upperCentralSeries G 0 := QuotientGroup.eq.mp he
    rw [upperCentralSeries_zero,Subgroup.mem_bot,inv_mul_eq_one] at h
    rw [P.Exp.injective h]
  | succ n ih =>
    intro x y he t
    let z := P.Exp.symm (P.Exp x / P.Exp y)
    have hz : P.Exp z ∈ upperCentralSeries G (n+1) := by
      rw [show P.Exp z = _ from P.Exp.apply_symm_apply _]
      exact QuotientGroup.eq_iff_div_mem.mp he
    have hu : centralProj G n (P.Exp x) = centralProj G n (P.Exp (z+y)) := by
      rw [P.central_add_of_scales ih _ _ hz,show P.Exp z = _ from P.Exp.apply_symm_apply _,
        div_mul_cancel]
    have hw := ih x _ hu t
    have hv := P.central_scale ih hz t
    rw [smul_add,P.central_add_of_scales ih _ _ hv] at hw
    have hle := upperCentralSeries_mono G (Nat.le_succ n)
    have hx : centralProj G (n+1) (P.Exp (t • x)) =
        centralProj G (n+1) (P.Exp (t • z) * P.Exp (t • y)) :=
      QuotientGroup.eq.mpr (hle (QuotientGroup.eq.mp hw))
    have hc : centralProj G (n+1) (P.Exp (t • z)) = 1 := (QuotientGroup.eq_one_iff _).mpr hv
    rwa [map_mul,hc,one_mul] at hx

/-- Key correction identity. The second logarithm need not lie in the
same upper central subgroup as the error. -/
theorem correction_mod_center {n : ℕ} (x y : W) (hx : P.Exp x ∈ upperCentralSeries G (n+1)) :
    (P.Exp (x+y))⁻¹ * (P.Exp x * P.Exp y) ∈ upperCentralSeries G n :=
  QuotientGroup.eq.mp (P.central_add_of_scales (P.scales n) x y hx)

end OneSided.LogCoordinates.GroupChart
