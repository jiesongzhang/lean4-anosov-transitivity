module

public import OneSided.FiberProducts
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Finite-time regularity from one-step matrices in local frames

For each center `p`, choose isometric coordinates `J p x` on the fiber at
nearby `x`, extended arbitrarily elsewhere. Continuity is tested only at
`p`, using `J p` at the source and `J (g p)` at the target. Along an orbit
segment use the same frame on the two sides of every intermediate point.
After cancellation, continuity of composition and inversion gives both
intrinsic operator norms. No continuity of the diagonal choice `J x x` is
needed.
-/

@[expose] public section

namespace OneSided.FiberCocycle

variable {M E : Type} {V : M → Type} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, NormedSpace ℝ (V x)] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : M → M} (A : ∀ x, V x ≃L[ℝ] V (g x)) (J : ∀ _ x : M, V x ≃ₗᵢ[ℝ] E)

/-- Product in frames centered at the two endpoints of the reference orbit. -/
def localProduct (n : ℕ) (p x : M) : E ≃L[ℝ] E :=
  inFrames (J p x) (J (g^[n] p) (g^[n] x)) (along g A n x)

theorem localProduct_zero (p x : M) :
    localProduct A J 0 p x = ContinuousLinearEquiv.refl ℝ E := by
  ext v
  exact (J p x).apply_symm_apply v

theorem localProduct_succ (n : ℕ) (p x : M) :
    localProduct A J (n + 1) p x =
      (inFrames (J p x) (J (g p) (g x)) (A x)).trans (localProduct A J n (g p) (g x)) := by
  ext v
  symm
  change J (g^[n] (g p)) (g^[n] (g x)) (along g A n (g x)
    ((J (g p) (g x)).symm (J (g p) (g x) (A x ((J p x).symm v))))) =
    J (g^[n] (g p)) (g^[n] (g x)) (along g A n (g x) (A x ((J p x).symm v)))
  rw [LinearIsometryEquiv.symm_apply_apply]

variable [MetricSpace M]

/-- Only the forward, one-step matrix is required to be continuous at
each center, with the two frame labels fixed as the argument varies. -/
def ContinuousInFrames : Prop :=
  ∀ p : M, ContinuousAt
    (fun x => (inFrames (J p x) (J (g p) (g x)) (A x)).toContinuousLinearMap) p

variable {A J}

theorem ContinuousInFrames.product (h : ContinuousInFrames A J) (hg : Continuous g)
    (n : ℕ) (p : M) :
    ContinuousAt (fun x => (localProduct A J n p x).toContinuousLinearMap) p := by
  induction n generalizing p with
  | zero =>
    simp only [localProduct_zero]
    exact continuousAt_const
  | succ n ih =>
    simp only [localProduct_succ]
    exact ((ih (g p)).comp' hg.continuousAt).clm_comp (h p)

theorem ContinuousInFrames.norm (h : ContinuousInFrames A J) (hg : Continuous g) (n : ℕ) :
    Continuous fun x => ‖(along g A n x).toContinuousLinearMap‖ := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  simpa only [localProduct, inFrames_norm] using (h.product hg n p).norm

variable [CompleteSpace E]

/-- Invert in the Banach algebra of bounded endomorphisms. -/
theorem continuousAt_symm_of_forward {L : M → E ≃L[ℝ] E} {p : M}
    (hf : ContinuousAt (fun x => (L x).toContinuousLinearMap) p) :
    ContinuousAt (fun x => (L x).symm.toContinuousLinearMap) p := by
  have h : ContinuousAt (fun x => ((L x).toUnit : E →L[ℝ] E)) p := hf
  have hi := (NormedRing.inverse_continuousAt (L p).toUnit).comp'
    (f := fun x => ((L x).toUnit : E →L[ℝ] E)) h
  simp only [Ring.inverse_unit] at hi
  exact hi

theorem ContinuousInFrames.inverse (h : ContinuousInFrames A J) (hg : Continuous g)
    (n : ℕ) (p : M) :
    ContinuousAt (fun x => (localProduct A J n p x).symm.toContinuousLinearMap) p :=
  continuousAt_symm_of_forward (h.product hg n p)

theorem ContinuousInFrames.inverse_norm (h : ContinuousInFrames A J) (hg : Continuous g)
    (n : ℕ) : Continuous fun x => ‖(along g A n x).symm.toContinuousLinearMap‖ := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  have he (x : M) : (localProduct A J n p x).symm =
      inFrames (J (g^[n] p) (g^[n] x)) (J p x) (along g A n x).symm := rfl
  simpa only [he, inFrames_norm] using (h.inverse hg n p).norm

theorem ContinuousInFrames.regular (h : ContinuousInFrames A J) (hg : Continuous g) (n : ℕ) :
    Continuous fun x => condition (along g A n x) :=
  (h.norm hg n).mul (h.inverse_norm hg n)

/-- Construct an intrinsic cocycle directly from one-step local continuity. -/
def ofLocalFrames (hg : Continuous g) (h : ContinuousInFrames A J) : FiberCocycle g V where
  step := A
  continuous := hg
  regular := h.regular hg

end OneSided.FiberCocycle
