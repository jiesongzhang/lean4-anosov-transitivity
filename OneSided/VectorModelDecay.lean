module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Inverse iterates on generalized expanding eigenspaces

The calculation only uses a finite binomial expansion. A real-linear
projection may be applied before taking the limit. This allows an
algebraic complexification without choosing a norm on it.
-/

@[expose] public section

namespace OneSided

open Filter Topology Module Module.End

variable {𝕜 M V : Type*} [NormedField 𝕜] [AddCommGroup M] [Module 𝕜 M]
    [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]

/-- For fixed Jordan index, the binomial factor is dominated by a
polynomial and the geometric term supplies the decay. -/
theorem tendsto_choose_smul_pow {β : 𝕜} (hβ : β ≠ 0) (hr : ‖β‖ < 1) (j : ℕ) :
    Tendsto (fun n : ℕ => n.choose j • β ^ (n - j)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one j (norm_nonneg β) hr).mul_const
    ((‖β‖ ^ j)⁻¹)
  rw [zero_mul] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [eventually_ge_atTop j] with n hn
  refine norm_nsmul_le.trans ?_
  rw [norm_pow, pow_sub₀ _ (norm_ne_zero_iff.mpr hβ) hn, ← mul_assoc]
  gcongr
  exact_mod_cast Nat.choose_le_pow n j

/-- A generalized eigenvector of height at most k has a truncated binomial
expansion for the n-th iterate, valid as soon as n is at least k. -/
theorem pow_apply_truncated (A : End 𝕜 M) {β : 𝕜} {x : M} {k : ℕ}
    (hk : ((A - β • 1) ^ k) x = 0) {n : ℕ} (hn : k ≤ n) :
    (A ^ n) x = ∑ j ∈ Finset.range k, (n.choose j • β ^ (n - j)) •
      ((A - β • 1) ^ j) x := by
  let N := A - β • 1
  have hc : Commute N (β • 1) := (Commute.one_right N).smul_right β
  have hN : N + β • 1 = A := sub_add_cancel _ _
  have hp : (A ^ n) x = ∑ j ∈ Finset.range (n + 1),
      (n.choose j • β ^ (n - j)) • (N ^ j) x := by
    conv_lhs => rw [← hN, hc.add_pow, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_apply_eq_comp, natCast_apply_eq_smul, map_nsmul, mul_apply_eq_comp,
      smul_pow, one_pow, LinearMap.smul_apply, one_apply_eq_self, map_smul, smul_assoc]
  rw [hp]
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.le_succ_of_le hn)) ?_
  intro j _ hj
  have hj' : k ≤ j := Nat.le_of_not_gt (mt Finset.mem_range.mpr hj)
  rw [pow_map_zero_of_le hj' hk, smul_zero]

/-- It suffices that the additive projection be continuous on each scalar line. -/
theorem tendsto_projected_pow_of_contracting (A : End 𝕜 M) (P : M →+ V)
    (hP : ∀ x, Continuous (fun z : 𝕜 => P (z • x)))
    {β : 𝕜} (hβ : β ≠ 0) (hr : ‖β‖ < 1) {x : M}
    (hx : x ∈ A.maxGenEigenspace β) :
    Tendsto (fun n : ℕ => P ((A ^ n) x)) atTop (𝓝 0) := by
  obtain ⟨k, hk⟩ := (A.mem_maxGenEigenspace β x).mp hx
  let g (j n : ℕ) := P ((n.choose j • β ^ (n - j)) • ((A - β • 1) ^ j) x)
  have ht (j : ℕ) : Tendsto (g j) atTop (𝓝 0) := by
    have h := ((hP (((A - β • 1) ^ j) x)).tendsto 0).comp (tendsto_choose_smul_pow hβ hr j)
    rw [zero_smul, map_zero] at h
    exact h
  have hsum := tendsto_finsetSum (f := g) (a := fun _ => (0 : V)) (Finset.range k)
    (fun j _ => ht j)
  rw [Finset.sum_const_zero] at hsum
  apply hsum.congr'
  filter_upwards [eventually_ge_atTop k] with n hn
  rw [pow_apply_truncated A hk hn, map_sum]

/-- Generalized eigenspaces are preserved when the operator and its
nonzero eigenvalue are both inverted. No diagonalizability is required. -/
theorem inverse_mem_maxGenEigenspace (A B : End 𝕜 M) (hab : A * B = 1) (hba : B * A = 1)
    {α : 𝕜} (ha : α ≠ 0) {x : M} (hx : x ∈ A.maxGenEigenspace α) :
    x ∈ B.maxGenEigenspace α⁻¹ := by
  obtain ⟨k, hk⟩ := (A.mem_maxGenEigenspace α x).mp hx
  refine (B.mem_maxGenEigenspace α⁻¹ x).mpr ⟨k, ?_⟩
  have hc : Commute B A := hba.trans hab.symm
  have h : Commute ((-α⁻¹) • B) (A - α • 1) :=
    (hc.sub_right ((Commute.one_right B).smul_right α)).smul_left _
  have he : B - α⁻¹ • 1 = (-α⁻¹) • B * (A - α • 1) := by
    rw [smul_mul_assoc, mul_sub, hba, mul_smul_comm, mul_one,
      neg_smul, smul_sub, inv_smul_smul₀ ha, neg_sub]
  rw [he, h.mul_pow, mul_apply_eq_comp, hk, map_zero]

/-- Negative iterates contract the full algebraic sum of expanding
generalized eigenspaces, even in the presence of Jordan blocks. -/
theorem tendsto_projected_pow_of_expanding (A B : End 𝕜 M) (hab : A * B = 1) (hba : B * A = 1)
    (P : M →+ V) (hP : ∀ x, Continuous (fun z : 𝕜 => P (z • x)))
    {x : M} (hx : x ∈ (⨆ α : 𝕜, ⨆ _ : 1 < ‖α‖, A.maxGenEigenspace α)) :
    Tendsto (fun n : ℕ => P ((B ^ n) x)) atTop (𝓝 0) := by
  let Q (y : M) := Tendsto (fun n : ℕ => P ((B ^ n) y)) atTop (𝓝 0)
  have hz : Q 0 := by simp [Q]; exact tendsto_const_nhds
  have ha (u v : M) (hu : Q u) (hv : Q v) : Q (u + v) := by
    simpa only [Q, map_add, add_zero] using hu.add hv
  refine Submodule.iSup_induction _ (motive := Q) hx ?_ hz ha
  intro α u hu
  refine Submodule.iSup_induction _ (motive := Q) hu ?_ hz ha
  intro hα v hv
  have hn : α ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hα)
  exact tendsto_projected_pow_of_contracting B P hP (inv_ne_zero hn)
    (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hα)
    (inverse_mem_maxGenEigenspace A B hab hba hn hv)

end OneSided
