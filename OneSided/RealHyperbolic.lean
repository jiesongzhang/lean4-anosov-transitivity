module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Detecting the spectrum of a real lift in a complex representation

Writing a complex vector as x + i y gives two equations in the real space.
An injective real-linear intertwiner is enough: if one choice of sign
maps to zero, the conjugate choice still detects the eigenvalue.
-/

@[expose] public section
open Function ComplexConjugate Module
namespace OneSided

variable {V M : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup M] [Module ℝ M]
  [Module ℂ M] [IsScalarTower ℝ ℂ M]

/-- The eigenvalue equation for the complexified real endomorphism. -/
def RealEigenvalue (L : Module.End ℝ V) (z : ℂ) : Prop :=
  ∃ x y : V, (x ≠ 0 ∨ y ≠ 0) ∧ L x = z.re • x - z.im • y ∧ L y = z.im • x + z.re • y

/-- Hyperbolicity of the actual linear map on the covering vector space. -/
def LiftHyperbolic (L : Module.End ℝ V) : Prop := ∀ z : ℂ, RealEigenvalue L z → ‖z‖ ≠ 1

theorem complex_intertwine_pair (L : Module.End ℝ V) (j : V →ₗ[ℝ] M)
    (A : Module.End ℂ M) (hj : ∀ x, j (L x) = A (j x)) (z : ℂ)
    {x y : V} (hx : L x = z.re • x - z.im • y) (hy : L y = z.im • x + z.re • y) :
    A (j x + Complex.I • j y) = z • (j x + Complex.I • j y) := by
  have hr (c : ℝ) (u : M) : c • u = (c : ℂ) • u :=
    (IsScalarTower.algebraMap_smul ℂ c u).symm
  rw [map_add,map_smul,← hj,← hj,hx,hy,map_sub,map_add,map_smul,map_smul,map_smul,map_smul]
  simp only [hr, smul_add,smul_smul]
  have hz : z * Complex.I = -z.im + (z.re : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [hz,add_smul,neg_smul]
  conv_rhs => lhs; rw [← Complex.re_add_im z,add_smul]
  rw [mul_comm Complex.I (z.im : ℂ),mul_comm Complex.I (z.re : ℂ)]
  abel

theorem complex_eigenvalue_or_conj (L : Module.End ℝ V) (j : V →ₗ[ℝ] M)
    (inj : Injective j) (A : Module.End ℂ M) (hj : ∀ x, j (L x) = A (j x)) {z : ℂ}
    (hz : RealEigenvalue L z) : A.HasEigenvalue z ∨ A.HasEigenvalue (conj z) := by
  obtain ⟨x,y,hne,hx,hy⟩ := hz
  by_cases hp : j x + Complex.I • j y = 0
  · right
    have hx' : L x = (conj z).re • x - (conj z).im • (-y) := by simp [hx]
    have hy' : L (-y) = (conj z).im • x + (conj z).re • (-y) := by
      simp [hy,add_comm]
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := j x + Complex.I • j (-y))
    refine ⟨Module.End.mem_eigenspace_iff.mpr (complex_intertwine_pair L j A hj _ hx' hy'), ?_⟩
    intro hm
    rw [map_neg,smul_neg,← sub_eq_add_neg,sub_eq_zero] at hm
    rw [← hm,← two_smul ℂ] at hp
    have h0 := (smul_eq_zero.mp hp).resolve_left two_ne_zero
    have h1 := (smul_eq_zero.mp (hm.symm.trans h0)).resolve_left Complex.I_ne_zero
    exact hne.elim (fun h => h (inj (h0.trans (map_zero j).symm)))
      (fun h => h (inj (h1.trans (map_zero j).symm)))
  · exact Or.inl (Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.mpr (complex_intertwine_pair L j A hj _ hx hy),hp⟩)

theorem lift_spectrum (L : Module.End ℝ V) (j : V →ₗ[ℝ] M) (inj : Injective j)
    (A : Module.End ℂ M) (hj : ∀ x, j (L x) = A (j x)) {r : ℝ} (hr : r < 1)
    (hspec : ∀ z, A.HasEigenvalue z → ‖z‖ = r ∨ 1 < ‖z‖) :
    LiftHyperbolic L ∧ ∀ z, RealEigenvalue L z → ‖z‖ < 1 → ‖z‖ = r := by
  have classify (z : ℂ) (hz : RealEigenvalue L z) : ‖z‖ = r ∨ 1 < ‖z‖ := by
    rcases complex_eigenvalue_or_conj L j inj A hj hz with h|h
    · exact hspec _ h
    · simpa only [Complex.norm_conj] using hspec _ h
  exact ⟨fun z hz => (classify z hz).elim (fun e => e ▸ hr.ne) (fun h => h.ne'),
    fun z hz h => (classify z hz).resolve_right h.not_gt⟩

end OneSided
