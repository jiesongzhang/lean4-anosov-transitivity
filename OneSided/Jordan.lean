module

public import OneSided.JordanIntrinsic

/-!
# The integral Jordan-block example

The block extension of an integral two by two matrix of determinant one
with positive reciprocal eigenvalues induces an Anosov diffeomorphism of
the four-torus. Its stable bundle has rank two, and the exact Euclidean
condition number is unbounded with zero logarithmic growth rate.

The construction accepts the spectral assumptions in the paper and
also works directly with the trace criterion. The matrix with rows
(2,1) and (1,1) yields a fully specified example.
-/

@[expose] public section
noncomputable section
namespace OneSided.Jordan
open Function Filter Topology Module

/-- The block matrix, lattice, smooth dynamics, distortion and classification
with the trivial finite group, all for the same torus automorphism. -/
def Example (A : SL) (r : ℝ) : Prop :=
  0 < r ∧ r < 1 ∧
  (matrix A).det = 1 ∧
  (∀ z : Space, grid (lift (linear A) z) ↔ grid z) ∧
  Semiconj q (lift (linear A)) (toral A) ∧
  (∀ x y, toral A (x+y) = toral A x + toral A y) ∧
  (∃ D : Spectrum A, D.r = r ∧ D.RiemannianExample ∧
    D.Formula (diff A) (diff_inverse A)) ∧
  (∀ n : ℕ, stableSpace.Ks (diff A) (diff_inverse A) n = stretch ((n:ℝ)/r)^2) ∧
  Tendsto (fun n : ℕ => stableSpace.Ks (diff A) (diff_inverse A) n / (n:ℝ)^2)
    atTop (𝓝 ((r⁻¹)^2)) ∧
  stableSpace.Equation11 (diff A) (diff_inverse A) ∧
  ¬ BddAbove (Set.range (stableSpace.Ks (diff A) (diff_inverse A))) ∧
  Mixing (toral A) ∧
  Nonempty (TorusClassification (toral A) 4 Unit r)

theorem Spectrum.example {A : SL} (D : Spectrum A) : Example A D.r := by
  refine ⟨D.pos,D.lt,matrix_det A,grid_iff A,semiconj A,toral_add A,
    ⟨D,rfl,D.riemannian,D.orthonormal_formula⟩,D.exact_Ks,?_,
    D.actual_equation11,D.actual_unbounded,D.mixing,D.classification⟩
  rw [D.actual_Ks]
  exact D.asymptotic

theorem example_of_eigenvalues (A : SL) {r : ℝ} (hr : 0 < r) (hl : r < 1)
    (hs : End.HasEigenvalue (realAction A) r)
    (hu : End.HasEigenvalue (realAction A) r⁻¹) : Example A r :=
  (Spectrum.ofEigenvalues A hr hl hs hu).example

theorem example_of_trace (A : SL) (ht : 2 < trace A) : Example A (root (trace A)) :=
  (Spectrum.ofTrace A ht).example

theorem cat_example : Example cat ((3 - Real.sqrt 5)/2) := by
  rw [← cat_rate]
  exact catSpectrum.example

end OneSided.Jordan
