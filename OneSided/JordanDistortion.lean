module

public import OneSided.JordanTorus
public import OneSided.JordanStable

/-!
# The growth rate on the invariant plane

The stable distortion tends to infinity, with leading coefficient
1/r². The logarithmic rate is zero. These conclusions hold directly
for restriction of the lifted map to the actual stable subspace.
-/

@[expose] public section
noncomputable section
namespace OneSided.Jordan.Spectrum
open Filter Topology

variable {A : SL} (D : Spectrum A)

/-- Distortion on the Euclidean subspace of vectors contracting to zero. -/
def Ks (n : ℕ) : ℝ := FiberCocycle.condition (restriction (linear A) D.pos D.stable n)

theorem Ks_power (n : ℕ) : D.Ks n = distortion (power D.pos n) :=
  condition (linear A) D.norm_v D.pos D.stable n

theorem Ks_bounds (n : ℕ) :
    1 + ((n:ℝ)/D.r)^2 ≤ D.Ks n ∧ D.Ks n ≤ (1+(n:ℝ)/D.r)^2 := by
  rw [D.Ks_power]
  exact distortion_power D.pos n

theorem Ks_eq : D.Ks = (cocycle D.pos (toral A).continuous).Ks := by
  funext n
  rw [D.Ks_power,max_distortion]

theorem growth (n : ℕ) (hn : 0 < n) :
    (n:ℝ)^2 ≤ D.Ks n ∧ D.Ks n ≤ (2/D.r)^2 * (n:ℝ)^2 := by
  rw [D.Ks_eq]
  exact quadratic D.pos (toral A).continuous D.lt n hn

/-- In the Euclidean metric the comparison in the example has a sharp limit. -/
theorem asymptotic :
    Tendsto (fun n : ℕ => D.Ks n / (n:ℝ)^2) atTop (𝓝 ((D.r⁻¹)^2)) := by
  have hl : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hu := (hl.add_const D.r⁻¹).pow 2
  rw [zero_add] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    change (D.r⁻¹)^2 ≤ D.Ks n / (n:ℝ)^2
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ (D.Ks_bounds n).1
    rw [div_eq_mul_inv,mul_pow,mul_comm ((D.r⁻¹)^2)]
    exact le_add_of_nonneg_left zero_le_one
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    change D.Ks n / (n:ℝ)^2 ≤ (1/(n:ℝ)+D.r⁻¹)^2
    rw [div_le_iff₀ (by positivity),← mul_pow,add_mul,one_div,inv_mul_cancel₀ hn'.ne',
      mul_comm D.r⁻¹,← div_eq_mul_inv]
    exact (D.Ks_bounds n).2

theorem diverges : Tendsto D.Ks atTop atTop := by
  apply tendsto_atTop_mono' atTop _ tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  exact le_trans (by nlinarith : (n:ℝ) ≤ (n:ℝ)^2) (D.growth n hn).1

theorem unbounded : ¬ BddAbove (Set.range D.Ks) := by
  rw [D.Ks_eq]
  exact Jordan.unbounded D.pos (toral A).continuous D.lt

theorem equation11 :
    Tendsto (fun n : ℕ => Real.log (D.Ks n) / (n:ℝ)) atTop (𝓝 0) := by
  rw [D.Ks_eq]
  exact Jordan.equation11 D.pos (toral A).continuous

end OneSided.Jordan.Spectrum
