module

public import OneSided.LocalFrames
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.Algebra.Module.Equiv.Submodule

/-!
# Restriction to a continuous invariant family of subspaces

Let `D x` act on a fixed real Hilbert space and take `W x` onto `W (g x)`.
The restricted operator norm is exactly the norm of the ambient map
precomposed with the orthogonal projection onto its source. For the
inverse, the source is the subspace at the *end* of the orbit segment.
This gives a frame-free construction from continuous ambient operators
and continuous orthogonal projections.
-/

@[expose] public section

namespace OneSided.FiberCocycle

variable {M X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {g : M → M} (D : M → X ≃L[ℝ] X) (W : M → Submodule ℝ X)
  (hinv : ∀ x, (W x).map (D x : X →ₗ[ℝ] X) = W (g x))

/-- The step on the actual invariant fibers. -/
def restrictedStep (x : M) : W x ≃L[ℝ] W (g x) :=
  (D x).ofSubmodules (W x) (W (g x)) (hinv x)

/-- Restricting the steps and composing agrees with the ambient product. -/
theorem restrictedAlong_apply (n : ℕ) (x : M) (v : W x) :
    (along g (V := fun y => ↥(W y)) (restrictedStep D W hinv) n x v : X) =
      segment g D n x v := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have hs : segment g D (n+1) x = (D x).trans (segment g D n (g x)) := by
      rw [Nat.add_comm n 1, segment_add]
      rfl
    rw [hs]
    exact ih (g x) (restrictedStep D W hinv x v)

theorem restrictedAlong_symm_apply (n : ℕ) (x : M) (v : W (g^[n] x)) :
    ((along g (V := fun y => ↥(W y)) (restrictedStep D W hinv) n x).symm v : X) =
      (segment g D n x).symm v := by
  apply (segment g D n x).injective
  rw [← restrictedAlong_apply D W hinv, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]

/-- Orthogonal projection extends a restricted operator with no increase
in norm, including when the source subspace is zero. -/
theorem norm_eq_comp_projection {S T : Submodule ℝ X} [S.HasOrthogonalProjection]
    (L : S ≃L[ℝ] T) (B : X ≃L[ℝ] X) (he : ∀ v : S, (L v : X) = B v) :
    ‖L.toContinuousLinearMap‖ = ‖B.toContinuousLinearMap.comp S.starProjection‖ := by
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro v
    have h := (B.toContinuousLinearMap.comp S.starProjection).le_opNorm (v : X)
    rw [ContinuousLinearMap.comp_apply, Submodule.starProjection_eq_self_iff.mpr v.property] at h
    change ‖(L v : X)‖ ≤ _
    rw [he]
    exact h
  · apply (B.toContinuousLinearMap.comp S.starProjection).opNorm_le_bound
      (norm_nonneg L.toContinuousLinearMap)
    intro v
    let w : S := ⟨S.starProjection v, S.starProjection_apply_mem v⟩
    change ‖B (w : X)‖ ≤ _
    rw [← he]
    exact (L.toContinuousLinearMap.le_opNorm w).trans
      (mul_le_mul_of_nonneg_left (S.norm_starProjection_apply_le v) (norm_nonneg _))

variable [∀ x, (W x).HasOrthogonalProjection]

/-- The two projections in the condition number are at different endpoints. -/
theorem restricted_condition (n : ℕ) (x : M) :
    condition (along g (V := fun y => ↥(W y)) (restrictedStep D W hinv) n x) =
      ‖(segment g D n x).toContinuousLinearMap.comp (W x).starProjection‖ *
      ‖(segment g D n x).symm.toContinuousLinearMap.comp (W (g^[n] x)).starProjection‖ := by
  unfold condition
  rw [norm_eq_comp_projection _ _ (restrictedAlong_apply D W hinv n x),
    norm_eq_comp_projection _ _ (restrictedAlong_symm_apply D W hinv n x)]

variable [MetricSpace M] [CompleteSpace X]

/-- Continuity of the restricted distortion follows from the two
one-step ambient data. No continuous basis of the subspaces is used. -/
theorem regular_restricted (hg : Continuous g)
    (hD : Continuous fun x => (D x).toContinuousLinearMap)
    (hW : Continuous fun x => (W x).starProjection) (n : ℕ) :
    Continuous fun x =>
      condition (along g (V := fun y => ↥(W y)) (restrictedStep D W hinv) n x) := by
  have hc : Continuous fun x => (segment g D n x).toContinuousLinearMap := by
    induction n with
    | zero =>
      change Continuous fun _ : M => ContinuousLinearMap.id ℝ X
      exact continuous_const
    | succ n ih => exact (hD.comp (hg.iterate n)).clm_comp ih
  have hi : Continuous fun x => (segment g D n x).symm.toContinuousLinearMap :=
    continuous_iff_continuousAt.mpr fun _ =>
      continuousAt_symm_of_forward (L := segment g D n) hc.continuousAt
  simp only [restricted_condition]
  exact (hc.clm_comp hW).norm.mul (hi.clm_comp (hW.comp (hg.iterate n))).norm

/-- Restrict an ambient linear cocycle to an invariant family on which
the orthogonal projections vary continuously in operator norm. -/
def ofInvariantSubspaces (hg : Continuous g)
    (hD : Continuous fun x => (D x).toContinuousLinearMap)
    (hW : Continuous fun x => (W x).starProjection) :
    FiberCocycle g (fun y => ↥(W y)) where
  step := restrictedStep D W hinv
  continuous := hg
  regular := regular_restricted D W hinv hg hD hW

open Filter
open scoped Topology

/-- Equation (1.1) as a limit involving only ambient operators and
projections. Both factors use the very same orbit segment. -/
theorem restricted_equation11_iff (hg : Continuous g)
    (hD : Continuous fun x => (D x).toContinuousLinearMap)
    (hW : Continuous fun x => (W x).starProjection) :
    (ofInvariantSubspaces D W hinv hg hD hW).Equation11 ↔
      Tendsto (fun n : ℕ => Real.log (⨆ x,
        ‖(segment g D n x).toContinuousLinearMap.comp (W x).starProjection‖ *
        ‖(segment g D n x).symm.toContinuousLinearMap.comp (W (g^[n] x)).starProjection‖) /
        (n : ℝ)) atTop (𝓝 0) := by
  simp only [Equation11, Ks, product, ofInvariantSubspaces, restricted_condition]

end OneSided.FiberCocycle
