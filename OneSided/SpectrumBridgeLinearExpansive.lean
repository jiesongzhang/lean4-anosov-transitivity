module

public import OneSided.SpectrumBridgeBounded

/-!
# Real hyperbolicity implies bounded expansivity

We use the pair of real equations defining a complex eigenvalue, so this
argument is independent of the choice of real frame and of the norm.
-/

@[expose] public section

open Function Module
namespace OneSided.SpectrumBridge

namespace RealAction
variable {d : ℕ} (A : RealAction d)

theorem matrix_injective : Injective A.matrix.toLin' := by
  intro x y h
  have hr : (fun i => (x i).re) = fun i => (y i).re :=
    A.injective (by rw [A.real_part,A.real_part,h])
  have hi : (fun i => (x i).im) = fun i => (y i).im :=
    A.injective (by rw [A.imag_part,A.imag_part,h])
  exact funext (fun i => Complex.ext (congrFun hr i) (congrFun hi i))

theorem eigen_pair {z : ℂ} (h : End.HasEigenvalue A.matrix.toLin' z) :
    RealEigenvalue A.toLinearEquiv.toLinearMap z := by
  obtain ⟨w,hw⟩ := h.exists_hasEigenvector
  refine ⟨fun i => (w i).re,fun i => (w i).im,?_,?_,?_⟩
  · by_contra! he
    exact hw.2 (funext (fun i => Complex.ext (congrFun he.1 i) (congrFun he.2 i)))
  · rw [show A.toLinearEquiv.toLinearMap _ = A _ from rfl,A.real_part,hw.apply_eq_smul]
    funext i
    simp [Complex.mul_re]
  · rw [show A.toLinearEquiv.toLinearMap _ = A _ from rfl,A.imag_part,hw.apply_eq_smul]
    funext i
    simp [Complex.mul_im,add_comm]

theorem bounded (hA : LiftHyperbolic A.toLinearEquiv.toLinearMap)
    {u : ℤ → Fin d → ℝ} (h : ∀ n, A (u n) = u (n+1)) (hb : ∃ C, ∀ n, ‖u n‖ ≤ C) :
    u 0 = 0 := by
  let w (n : ℤ) (j : Fin d) := (u n j : ℂ)
  have hw (n) : A.matrix.toLin' (w n) = w (n+1) := by
    have hr := A.real_part (w n)
    have hi := A.imag_part (w n)
    simp only [w,Complex.ofReal_re,Complex.ofReal_im,show (fun _ : Fin d => (0:ℝ)) = 0 from rfl,
      map_zero,h] at hr hi
    exact funext (fun j => Complex.ext (congrFun hr.symm j) (congrFun hi.symm j))
  have hb' : ∃ C, ∀ n, ‖w n‖ ≤ C := by
    obtain ⟨C,hC⟩ := hb
    refine ⟨C,fun n => (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (hC n))).mpr ?_⟩
    intro j
    rw [show w n j = (u n j : ℂ) from rfl,Complex.norm_real]
    exact (norm_le_pi_norm _ j).trans (hC n)
  have hz := bounded_zero A.matrix.toLin' A.matrix_injective
    (fun z he => hA z (A.eigen_pair he)) hw hb'
  exact funext (fun i => congrArg Complex.re (congrFun hz i))

end RealAction

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (A : X ≃L[ℝ] X) (hA : LiftHyperbolic A.toLinearEquiv.toLinearMap)

include hA in
theorem hyperbolic_bounded_zero {u : ℤ → X}
    (h : ∀ n, A (u n) = u (n+1)) (hb : ∃ C, ∀ n, ‖u n‖ ≤ C) :
    u 0 = 0 := by
  let e := (Module.finBasis ℝ X).equivFun.symm.toContinuousLinearEquiv
  let B : RealAction (finrank ℝ X) := (e.trans A).trans e.symm
  have he (x) : e (B x) = A (e x) := e.apply_symm_apply _
  have hB : LiftHyperbolic B.toLinearEquiv.toLinearMap := by
    rintro z ⟨x,y,hne,hx,hy⟩
    apply hA z
    refine ⟨e x,e y,?_,?_,?_⟩
    · simpa using hne
    · change B x = _ at hx
      change A (e x) = _
      rw [← he,hx,map_sub,map_smul,map_smul]
    · change B y = _ at hy
      change A (e y) = _
      rw [← he,hy,map_add,map_smul,map_smul]
  let v (n : ℤ) := e.symm (u n)
  have hv (n) : B (v n) = v (n+1) := by
    apply e.injective
    rw [he]
    simp only [v,e.apply_symm_apply,h]
  obtain ⟨C,hC⟩ := hb
  have hbound (n) : ‖v n‖ ≤ ‖e.symm.toContinuousLinearMap‖ * C :=
    (e.symm.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hC n) (norm_nonneg _))
  exact e.symm.injective ((B.bounded hB hv ⟨_,hbound⟩).trans (map_zero _).symm)

include hA in
theorem linear_expansive : BoundedExpansive A.toHomeomorph := by
  rintro x y ⟨C,hC⟩
  let F := A.toHomeomorph
  let u (n : ℤ) := (F^n) x - (F^n) y
  have h (n) : A (u n) = u (n+1) := by
    unfold u
    rw [add_comm n,Dynamics.homeomorph_zpow_add_apply,Dynamics.homeomorph_zpow_add_apply,
      zpow_one,map_sub]
    rfl
  have hu := hyperbolic_bounded_zero A hA h ⟨C,fun n => by rw [← dist_eq_norm]; exact hC n⟩
  exact sub_eq_zero.mp (by simpa [u] using hu)

end OneSided.SpectrumBridge
