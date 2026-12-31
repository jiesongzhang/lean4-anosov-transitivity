module

public import OneSided.UnstableRegularJet

/-!
# Differentiating a contracted two-point recurrence

The two-point function need not be the difference of a globally
chosen section. Its recurrence has a differentiable source term and
an error which is evaluated at the preceding pair of endpoints.
-/

@[expose] public section
noncomputable section
open Function Filter Set Topology
open scoped ContDiff
namespace OneSided.UnstableRegular

variable {W E B : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {s t : W × W → E} {x : W} {A D : W →L[ℝ] E} {r q : ℝ}

theorem Jet.bound (h : Jet s x A) :
    ∀ᶠ p in 𝓝 (x,x), ‖s p‖ ≤ (‖A‖+1)*‖p.1-p.2‖ := by
  filter_upwards [h _ zero_lt_one] with p hp
  rw [add_mul]
  exact (norm_le_norm_sub_add (s p) (A (p.1-p.2))).trans
    ((add_le_add hp (A.le_opNorm _)).trans_eq (add_comm _ _))

structure Step (s t : W × W → E) (x : W) where
  g : W → W
  Dg : W →L[ℝ] W
  dg : Jet (delta g) x Dg
  u : W × W → E
  Du : W →L[ℝ] E
  du : Jet u x Du
  L : W × W → E →L[ℝ] E
  cont : ContinuousAt L (x,x)
  small : ‖L (x,x)‖ * (‖Dg‖+1) < 1/2
  eq : ∀ᶠ p in 𝓝 (x,x), s p = u p + L p (t (g p.1,g p.2))

namespace Step
variable (R : Step s t x)

theorem continuous : ContinuousAt R.g x := (jet_delta.mp R.dg).hasFDerivAt.continuousAt

theorem local_bound : ∀ᶠ p in 𝓝 (x,x),
    ‖R.L p‖ ≤ 1/2 ∧ ‖R.L p‖ * ‖R.g p.1-R.g p.2‖ ≤ 1/2 * ‖p.1-p.2‖ := by
  have hc : ∀ᶠ p in 𝓝 (x,x), ‖R.L p‖ * (‖R.Dg‖+1) < 1/2 :=
    (R.cont.norm.mul continuousAt_const).eventually (gt_mem_nhds R.small)
  filter_upwards [hc,R.dg.bound] with p hp hb
  refine ⟨(le_mul_of_one_le_right (norm_nonneg _) (by simp)).trans hp.le,?_⟩
  apply (mul_le_mul_of_nonneg_left hb (norm_nonneg (R.L p))).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hp.le (norm_nonneg _)

theorem shrink : ∀ᶠ p in 𝓝 (x,x), ∀ C z : ℝ, 2*(‖R.Du‖+1) ≤ C → 0 ≤ z →
    ‖t (R.g p.1,R.g p.2)‖ ≤ C * ‖R.g p.1-R.g p.2‖ + z →
    ‖s p‖ ≤ C * ‖p.1-p.2‖ + z/2 := by
  filter_upwards [R.local_bound,R.du.bound,R.eq] with p hp hu he C z hC hz h
  have hn : 0 ≤ C := le_trans (by positivity) hC
  have ht := ((R.L p).le_opNorm _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))
  rw [mul_add,mul_left_comm] at ht
  have hb := add_le_add (mul_le_mul_of_nonneg_left hp.2 hn)
    (mul_le_mul_of_nonneg_right hp.1 hz)
  rw [he]
  apply (norm_add_le _ _).trans
  apply (add_le_add hu (ht.trans hb)).trans
  nlinarith [mul_le_mul_of_nonneg_right hC (norm_nonneg (p.1-p.2))]

theorem improve {A : W →L[ℝ] E} (hr : 0 < r) (h : Fits t (R.g x) A r) :
    ∃ D, Fits s x D (3/4*r) := by
  let v := fun p : W × W => R.u p + R.L p (A (R.g p.1-R.g p.2))
  have hd : Jet v x (R.Du + (R.L (x,x)).comp (A.comp R.Dg)) :=
    R.du.add ((R.dg.apply (T := fun _ => A) continuousAt_const).apply R.cont)
  have hg := R.continuous.tendsto.prodMap_nhds R.continuous.tendsto
  refine ⟨R.Du + (R.L (x,x)).comp (A.comp R.Dg),?_⟩
  filter_upwards [R.local_bound,R.eq,hg.eventually h,hd (r/4) (by positivity)] with p hp he h₁ h₂
  have hv : s p - v p = R.L p (t (R.g p.1,R.g p.2)-A (R.g p.1-R.g p.2)) := by
    rw [he,map_sub]
    exact add_sub_add_left_eq_sub _ _ _
  have h₃ : ‖s p - v p‖ ≤ r * (1/2 * ‖p.1-p.2‖) := by
    rw [hv]
    apply ((R.L p).le_opNorm _).trans
    apply (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hp.2 hr.le
  exact (norm_sub_le_norm_sub_add_norm_sub _ (v p) _).trans
    ((add_le_add h₃ h₂).trans_eq (by ring))

end Step
end OneSided.UnstableRegular
