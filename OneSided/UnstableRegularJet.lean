module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Linear approximation of two-point functions

Keeping two variable endpoints allows the contraction to give strict
differentiability, including continuity of the resulting derivative.
-/

@[expose] public section
noncomputable section
open Function Filter Set Topology
open scoped ContDiff
namespace OneSided.UnstableRegular

variable {W E B : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {s t : W × W → E} {x : W} {A D : W →L[ℝ] E} {r q : ℝ}

def Fits (s : W × W → E) (x : W) (A : W →L[ℝ] E) (r : ℝ) : Prop :=
  ∀ᶠ p : W × W in 𝓝 (x,x), ‖s p - A (p.1-p.2)‖ ≤ r * ‖p.1-p.2‖

def Jet (s : W × W → E) (x : W) (A : W →L[ℝ] E) : Prop :=
  ∀ ε : ℝ, 0 < ε → Fits s x A ε

def delta (f : W → E) (p : W × W) := f p.1 - f p.2

theorem jet_delta {f : W → E} : Jet (delta f) x A ↔ HasStrictFDerivAt f A x := by
  rw [hasStrictFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  rfl

theorem Fits.diff (h : Fits s x A r) (h' : Fits s x D q)
    (hr : 0 ≤ r) (hq : 0 ≤ q) : ‖A-D‖ ≤ r+q := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have ht : Tendsto (fun u : ℝ => (x + u • v,x)) (𝓝[>] 0) (𝓝 (x,x)) := by
    have h₁ := ((continuous_const (y := x)).add
      ((continuous_id (X := ℝ)).smul (continuous_const (y := v)))).prodMk (continuous_const (y := x))
    simpa using! (h₁.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hpos : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < u := self_mem_nhdsWithin
  obtain ⟨u,hu,h₁,h₂⟩ := (hpos.and
    ((ht.eventually h).and (ht.eventually h'))).exists
  have hb : ‖(A-D) (u • v)‖ ≤ (r+q) * ‖u • v‖ := by
    simp only [add_sub_cancel_left] at h₁ h₂
    have e : A (u • v)-D (u • v) = (s (x + u • v,x)-D (u • v)) -
        (s (x + u • v,x)-A (u • v)) := by abel
    rw [sub_apply,e,add_comm r q,add_mul]
    exact (norm_sub_le _ _).trans (add_le_add h₂ h₁)
  have hu' : 0 < u := hu
  rw [map_smul,norm_smul,norm_smul,mul_left_comm,Real.norm_of_nonneg hu'.le] at hb
  exact le_of_mul_le_mul_left hb hu'

theorem Jet.zero : Jet (fun _ : W × W => (0 : E)) x 0 :=
  fun ε hε => Eventually.of_forall fun t => by simp [mul_nonneg hε.le]

theorem Jet.add (h : Jet s x A) (h' : Jet t x D) : Jet (fun p => s p+t p) x (A+D) := by
  intro ε hε
  filter_upwards [h _ (half_pos hε),h' _ (half_pos hε)] with p hp ht
  rw [add_apply,add_sub_add_comm]
  exact (norm_add_le _ _).trans ((add_le_add hp ht).trans_eq (by rw [← add_mul,add_halves]))

theorem Jet.apply (h : Jet s x A) {T : W × W → E →L[ℝ] B}
    (hT : ContinuousAt T (x,x)) :
    Jet (fun p => T p (s p)) x ((T (x,x)).comp A) := by
  intro ε hε
  let d := ε / (‖T (x,x)‖ + 1)
  have hd : 0 < d := by unfold d; positivity
  have he : ‖T (x,x)‖ * d + ‖T (x,x)-T (x,x)‖ * ‖A‖ < ε := by
    simp only [sub_self,norm_zero,zero_mul,add_zero,d]
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
    nlinarith
  have hc : ∀ᶠ p in 𝓝 (x,x), ‖T p‖ * d + ‖T p - T (x,x)‖ * ‖A‖ < ε :=
    ((hT.norm.mul continuousAt_const).add
      ((hT.sub continuousAt_const).norm.mul continuousAt_const)).eventually (gt_mem_nhds he)
  filter_upwards [hc,h d hd] with p hp hs
  let v := p.1-p.2
  have heq : T p (s p) - (T (x,x)).comp A v =
      T p (s p - A v) + (T p-T (x,x)) (A v) := by
    rw [map_sub (T p),sub_apply,ContinuousLinearMap.comp_apply]
    abel
  rw [heq]
  apply (norm_add_le _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right hp.le (norm_nonneg _))
  rw [add_mul,mul_assoc,mul_assoc]
  exact add_le_add (((T p).le_opNorm _).trans (mul_le_mul_of_nonneg_left hs (norm_nonneg _)))
    (((T p-T (x,x)).le_opNorm _).trans (mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)))

end OneSided.UnstableRegular
