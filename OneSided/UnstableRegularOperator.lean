module

public import OneSided.UnstableRegularStep

/-!
# The off-diagonal two-point recurrence

Use the stable projection at the second endpoint and the unstable
projection at the first. The inverse derivative on the right of the
error term thus acts on the unstable space only.
-/

@[expose] public section
noncomputable section
open Function Filter Set Topology
open scoped ContDiff
namespace OneSided.UnstableRegular

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
open ContinuousLinearMap

def sandwich (A B : (W →L[ℝ] W)) : (W →L[ℝ] W) →L[ℝ] (W →L[ℝ] W) :=
  (compL ℝ W W W A).comp ((compL ℝ W W W).flip B)

theorem sandwich_bound (A B : (W →L[ℝ] W)) : ‖sandwich A B‖ ≤ ‖A‖ * ‖B‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro V
  change ‖A * (V * B)‖ ≤ _
  rw [mul_right_comm,mul_assoc]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))

theorem continuous_sandwich {X : Type} [TopologicalSpace X] {f g : X → (W →L[ℝ] W)} {x : X}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun y => sandwich (f y) (g y)) x :=
  ((compL ℝ W W W).continuous.continuousAt.comp hf).clm_comp
    ((compL ℝ W W W).flip.continuous.continuousAt.comp hg)

def off (Q : W → (W →L[ℝ] W)) (p : W × W) := (1-Q p.2)*Q p.1

lemma off_eq {A B D P P' Q Q' : (W →L[ℝ] W)}
    (ha : A*B = 1) (hd : (1-Q')*D*(1-P') = (1-Q')*D)
    (hb : P*B*Q = B*Q) :
    (1-Q')*Q = sandwich (1-Q') (B*Q) (A-D) +
        sandwich ((1-Q')*D) (B*Q) ((1-P')*P) := by
  change (1-Q')*Q = (1-Q')*((A-D)*(B*Q)) + (1-Q')*D*((1-P')*P*(B*Q))
  rw [← mul_assoc (1-Q') (A-D),mul_sub,sub_mul _ _ (B*Q),
    ← mul_assoc ((1-Q')*D) ((1-P')*P),← mul_assoc ((1-Q')*D) (1-P'),hd,
    mul_assoc ((1-Q')*D) P,← mul_assoc P,hb,sub_add_cancel,
    mul_assoc (1-Q'),← mul_assoc A,ha,one_mul]

variable {A B Q T : W → (W →L[ℝ] W)} {g : W → W} {x : W}

theorem operator_step (hq : ContinuousAt Q x) (ha : ContDiffAt ℝ 1 A x)
    (hg : HasStrictFDerivAt g (B x) x) (hb : ContinuousAt B x)
    (hs : ‖(1-Q x)*A x‖ * ‖B x*Q x‖ * (‖B x‖+1) < 1/2)
    (he : ∀ᶠ y in 𝓝 x, A y * B y = 1 ∧
      (1-Q y)*A y*(1-T (g y)) = (1-Q y)*A y ∧ T (g y)*B y*Q y = B y*Q y) :
    ∃ R : Step (off Q) (off T) x, R.g = g := by
  let H := fun p : W × W => sandwich (1-Q p.2) (B p.1*Q p.1)
  let J := fun p : W × W => sandwich ((1-Q p.2)*A p.2) (B p.1*Q p.1)
  have h₁ : ContinuousAt (fun p : W × W => 1-Q p.2) (x,x) :=
    (continuousAt_const.sub hq).comp (f := Prod.snd) (x := (x,x)) continuousAt_snd
  have h₂ : ContinuousAt (fun p : W × W => B p.1*Q p.1) (x,x) :=
    (hb.mul hq).comp (f := Prod.fst) (x := (x,x)) continuousAt_fst
  have hH : ContinuousAt H (x,x) := continuous_sandwich h₁ h₂
  have hJ : ContinuousAt J (x,x) := continuous_sandwich
    (h₁.mul (ha.continuousAt.comp (f := Prod.snd) (x := (x,x)) continuousAt_snd)) h₂
  have hD := jet_delta.mpr (ha.hasStrictFDerivAt_fderiv one_ne_zero)
  refine ⟨⟨g,B x,jet_delta.mpr hg,_,_,hD.apply hH,J,hJ,?_,?_⟩,rfl⟩
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (sandwich_bound _ _) (by positivity)) hs
  · filter_upwards [prod_mem_nhds he he] with t ht
    exact off_eq ht.1.1 ht.2.2.1 ht.1.2.2

end OneSided.UnstableRegular
