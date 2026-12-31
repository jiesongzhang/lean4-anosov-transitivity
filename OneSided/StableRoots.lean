module

public import OneSided.SpectrumBridgeLinear
public import OneSided.RealHyperbolic

/-!
# Real and imaginary parts in the spectral comparison

The complex operator on the model Lie algebra is compared with the
complex matrix in the stable coordinate chart. A pair of real vectors
satisfying the coupled equations detects a characteristic root, including
when one of its real components is zero.
-/

@[expose] public section
noncomputable section
open Function Module
namespace OneSided

section Pairs
variable {V M : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup M] [Module ℝ M] [Module ℂ M] [IsScalarTower ℝ ℂ M]

/-- The real subspace and its imaginary translate give a direct sum. -/
def IsRealForm (j : V →ₗ[ℝ] M) : Prop :=
  Bijective fun p : V × V => j p.1 + Complex.I • j p.2

def rotatePair (x y : V) (z : ℂ) := z.re • x - z.im • y

theorem complex_smul_pair (j : V →ₗ[ℝ] M) (x y : V) (z : ℂ) :
    z • (j x + Complex.I • j y) =
      j (rotatePair x y z) + Complex.I • j (rotatePair x y (-Complex.I * z)) := by
  have hr (c : ℝ) (u : M) : c • u = (c : ℂ) • u :=
    (IsScalarTower.algebraMap_smul ℂ c u).symm
  have hz : z * Complex.I = -z.im + (z.re : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  have ha : (-Complex.I * z).re = z.im := by simp
  have hb : (-Complex.I * z).im = -z.re := by simp
  unfold rotatePair
  rw [ha,hb,neg_smul,sub_neg_eq_add,map_sub,map_add,map_smul,map_smul,map_smul,map_smul]
  simp only [hr,smul_add,smul_smul]
  rw [hz,add_smul,neg_smul]
  conv_lhs => lhs; rw [← Complex.re_add_im z,add_smul]
  rw [mul_comm Complex.I (z.im : ℂ),mul_comm Complex.I (z.re : ℂ)]
  abel

/-- A complex eigenvector gives a whole real invariant plane, possibly
degenerate to a line. No topology on M is used. -/
theorem IsRealForm.eigen_orbit {j : V →ₗ[ℝ] M} (h : IsRealForm j)
    (F : V → V) (A : End ℂ M) (hF : ∀ x, j (F x) = A (j x))
    {z : ℂ} (hz : A.HasEigenvalue z) :
    ∃ x y : V, (x ≠ 0 ∨ y ≠ 0) ∧
      ∀ c, F (rotatePair x y c) = rotatePair x y (z*c) := by
  obtain ⟨v,hv⟩ := hz.exists_hasEigenvector
  obtain ⟨⟨x,y⟩,hxy⟩ := h.2 v
  change j x + Complex.I • j y = v at hxy
  refine ⟨x,y,?_,?_⟩
  · by_contra! he
    exact hv.2 (by rw [← hxy,he.1,he.2,map_zero,smul_zero,zero_add])
  intro c
  have eh : A (c • (j x + Complex.I • j y)) = (z*c) • (j x + Complex.I • j y) := by
    rw [hxy,map_smul,hv.apply_eq_smul,smul_smul,mul_comm]
  rw [complex_smul_pair,complex_smul_pair,map_add,map_smul,← hF,← hF] at eh
  exact congrArg Prod.fst (h.1 (a₁ := (F (rotatePair x y c),
    F (rotatePair x y (-Complex.I*c)))) (a₂ := (rotatePair x y (z*c),
      rotatePair x y (-Complex.I*(z*c)))) eh)

end Pairs

namespace SpectrumBridge.RealAction
variable {d : ℕ} {σ : Fin d → ℂ}

theorem imag_part (A : RealAction d) (w : Fin d → ℂ) :
    A (fun i => (w i).im) = fun i => (A.matrix.toLin' w i).im := by
  have h := A.real_part (-Complex.I • w)
  rw [map_smul] at h
  simpa [Complex.mul_re] using h

/-- The characteristic polynomial is that of the stable chart itself. -/
theorem mem_roots_of_pair (A : RealAction d) (h : A.Roots σ) {z : ℂ}
    (he : RealEigenvalue A.toLinearEquiv.toLinearMap z) : ∃ i, σ i = z := by
  obtain ⟨x,y,hne,hx,hy⟩ := he
  change A x = _ at hx
  change A y = _ at hy
  let w (i : Fin d) : ℂ := ⟨x i,y i⟩
  have hw : w ≠ 0 := by
    intro e
    have ex : x = 0 := funext fun i => congrArg Complex.re (congrFun e i)
    have ey : y = 0 := funext fun i => congrArg Complex.im (congrFun e i)
    exact hne.elim (fun hn => hn ex) (fun hn => hn ey)
  have eh : A.matrix.toLin' w = z • w := by
    funext i
    apply Complex.ext
    · have e := (congrFun (A.real_part w).symm i).trans (congrFun hx i)
      simpa [w,Complex.mul_re] using e
    · have e := (congrFun (A.imag_part w).symm i).trans (congrFun hy i)
      simpa [w,Complex.mul_im,add_comm] using e
  have hev : Module.End.HasEigenvalue A.matrix.toLin' z :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr eh,hw⟩
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin',
    ← Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero,
    show A.matrix.charpoly.roots = _ from h] at hev
  obtain ⟨i,_,hi⟩ := Multiset.mem_map.mp hev
  exact ⟨i,hi⟩

end SpectrumBridge.RealAction
end OneSided
