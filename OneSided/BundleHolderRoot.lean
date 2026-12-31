module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# A smooth local square root of a real Gram operator

At the identity the derivative of the squaring map is twice the
identity, even in the noncommutative endomorphism algebra. Its local
inverse preserves self-adjointness by uniqueness.
-/

@[expose] public section
noncomputable section
open Filter Topology
open scoped InnerProduct
namespace OneSided.BundleHolder

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]

theorem square_root :
    ∃ F : (E →L[ℝ] E) → (E →L[ℝ] E),
      F 1 = 1 ∧ ContDiffAt ℝ 1 F 1 ∧
      ∀ᶠ A in 𝓝 (1 : E →L[ℝ] E), A† = A → (F A)†.comp (F A) = A := by
  let D : (E →L[ℝ] E) ≃L[ℝ] (E →L[ℝ] E) :=
    (LinearEquiv.smulOfNeZero ℝ _ 2 (by norm_num)).toContinuousLinearEquiv
  let f (A : E →L[ℝ] E) := A.comp A
  have hd : HasFDerivAt f (D : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E)) 1 := by
    have h := hasFDerivAt_id (𝕜 := ℝ) (1 : E →L[ℝ] E)
    convert h.clm_comp h using 1
    · rfl
    ext A v
    change ((2:ℝ) • A) v = A v + A v
    rw [two_smul]; rfl
  have hc : ContDiffAt ℝ 1 f 1 := contDiffAt_id.clm_comp contDiffAt_id
  let e := hc.toOpenPartialHomeomorph f hd one_ne_zero
  have hs : (1 : E →L[ℝ] E) ∈ e.source :=
    hc.mem_toOpenPartialHomeomorph_source hd one_ne_zero
  have ht : (1 : E →L[ℝ] E) ∈ e.target := e.map_source hs
  have he : e.symm 1 = 1 := e.left_inv hs
  have hg : ContDiffAt ℝ 1 e.symm 1 := hc.to_localInverse hd one_ne_zero
  refine ⟨e.symm,he,hg,?_⟩
  have ha : ContinuousAt (fun A => (e.symm A)†) 1 :=
    ContinuousLinearMap.adjoint.continuous.continuousAt.comp hg.continuousAt
  have h₁ : (e.symm 1)† ∈ e.source := by
    rw [he,ContinuousLinearMap.adjoint_one]
    exact hs
  filter_upwards [e.open_target.mem_nhds ht,ha.eventually (e.open_source.mem_nhds h₁)]
    with A hA hA' ha'
  have hb : (e.symm A).comp (e.symm A) = A := e.right_inv hA
  have hba : (e.symm A)† = e.symm A := by
    apply e.injOn hA' (e.map_target hA)
    change ((e.symm A)†).comp ((e.symm A)†) = (e.symm A).comp (e.symm A)
    rw [← ContinuousLinearMap.adjoint_comp,hb,ha']
  rw [hba,hb]

end OneSided.BundleHolder

