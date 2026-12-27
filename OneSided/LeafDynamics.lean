module

public import OneSided.OrbitDistance
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Dynamics in the intrinsic metric of an orbit leaf

The actual homeomorphism and its inverse act on the stable sets. Applying
them to minimizing orbit paths gives intrinsic bounds on every pair of
points of a leaf. These bounds also control all the iterated leaf maps.
-/

@[expose] public section

open Function

namespace OneSided.OrbitLeaf

variable {M : Type} [MetricSpace M] {g : M ≃ₜ M} {A : PathAtlas g} {x : M}

/-- Restriction of the ambient map to the leaf at x. -/
def advance (p : OrbitLeaf A x) : OrbitLeaf A (g x) :=
  ⟨g p.pt, by
    obtain ⟨_,hp⟩ := A.finite p.stable
    exact A.asymptotic hp.forward⟩

/-- Restriction of the ambient inverse to the leaf at g x. -/
def retreat (p : OrbitLeaf A (g x)) : OrbitLeaf A x :=
  ⟨g.symm p.pt, by
    obtain ⟨L,hp⟩ := A.finite p.stable
    have h : Reach g A.θ L (g x) (g (g.symm p.pt)) := by rwa [g.apply_symm_apply]
    exact A.asymptotic (h.pull A.nonneg hp.nonneg A.H_ge A.product A.inverse)⟩

@[simp] theorem advance_pt (p : OrbitLeaf A x) : (advance p).pt = g p.pt := rfl

@[simp] theorem retreat_pt (p : OrbitLeaf A (g x)) : (retreat p).pt = g.symm p.pt := rfl

@[simp] theorem advance_center (A : PathAtlas g) (x : M) :
    advance (center A x) = center A (g x) := rfl

@[simp] theorem retreat_advance (p : OrbitLeaf A x) : retreat (advance p) = p :=
  OrbitLeaf.ext (g.symm_apply_apply p.pt)

@[simp] theorem advance_retreat (p : OrbitLeaf A (g x)) : advance (retreat p) = p :=
  OrbitLeaf.ext (g.apply_symm_apply p.pt)

variable [CompactSpace M]

theorem contract (p q : OrbitLeaf A x) : dist (advance p) (advance q) ≤ A.θ * dist p q :=
  dist_le _ _ (p.reach_dist q).forward

theorem inverse_bound (p q : OrbitLeaf A (g x)) :
    dist (retreat p) (retreat q) ≤ A.H * dist p q := by
  have h : Reach g A.θ (dist p q) (g (g.symm p.pt)) (g (g.symm q.pt)) := by
    simpa only [g.apply_symm_apply] using p.reach_dist q
  exact dist_le _ _ (h.pull A.nonneg dist_nonneg A.H_ge A.product A.inverse)

/-- The one-step homeomorphism in intrinsic leaf topologies. -/
noncomputable def step (A : PathAtlas g) (x : M) : OrbitLeaf A x ≃ₜ OrbitLeaf A (g x) where
  toFun := advance
  invFun := retreat
  left_inv := retreat_advance
  right_inv := advance_retreat
  continuous_toFun := (LipschitzWith.of_dist_le_mul (K := ⟨A.θ, A.nonneg⟩) contract).continuous
  continuous_invFun := (LipschitzWith.of_dist_le_mul (K := ⟨A.H, zero_le_one.trans A.H_ge⟩)
    inverse_bound).continuous

/-- The iterate from the leaf at x to that at gⁿ x. -/
noncomputable def iterate (A : PathAtlas g) (x : M) : (n : ℕ) → OrbitLeaf A x ≃ₜ OrbitLeaf A (g^[n] x)
  | 0 => Homeomorph.refl _
  | n+1 => (step A x).trans (iterate A (g x) n)

@[simp] theorem iterate_pt (n : ℕ) (p : OrbitLeaf A x) :
    (iterate A x n p).pt = g^[n] p.pt := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (advance p)

@[simp] theorem iterate_symm_pt (n : ℕ) (p : OrbitLeaf A (g^[n] x)) :
    ((iterate A x n).symm p).pt = g.symm^[n] p.pt := by
  have h := iterate_pt n ((iterate A x n).symm p)
  rw [Homeomorph.apply_symm_apply] at h
  rw [h, (show LeftInverse (⇑g.symm) (⇑g) from g.left_inv).iterate n]

theorem iterate_contract (n : ℕ) (p q : OrbitLeaf A x) :
    dist (iterate A x n p) (iterate A x n q) ≤ A.θ ^ n * dist p q := by
  induction n generalizing x with
  | zero => rw [pow_zero, one_mul]; exact le_rfl
  | succ n ih =>
    rw [pow_succ, mul_assoc]
    exact (ih (advance p) (advance q)).trans
      (mul_le_mul_of_nonneg_left (contract p q) (pow_nonneg A.nonneg n))

theorem iterate_inverse_bound (n : ℕ) (p q : OrbitLeaf A (g^[n] x)) :
    dist ((iterate A x n).symm p) ((iterate A x n).symm q) ≤ A.H ^ n * dist p q := by
  have h : Reach g A.θ (dist p q) (g^[n] ((iterate A x n).symm p).pt)
      (g^[n] ((iterate A x n).symm q).pt) := by
    rw [← iterate_pt, ← iterate_pt, Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
    exact p.reach_dist q
  exact dist_le _ _ (h.pull_iterate A.nonneg dist_nonneg A.H_ge A.product A.inverse)

end OneSided.OrbitLeaf
