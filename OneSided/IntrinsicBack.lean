module

public import OneSided.LeafDynamics
public import OneSided.LeafBalls

/-!
# Canonical pullbacks of an intrinsic stable leaf

A disk pulls back to a leaf based at the previous center. The maps below
use the ambient inverse iterate on points, with the intrinsic metric at each
time. No charts or choices of a particular minimizing segment enter the maps.
-/

@[expose] public section

open Function
namespace OneSided.OrbitLeaf

variable {M : Type} [MetricSpace M] [CompactSpace M] {g : M ≃ₜ M}
  {A : PathAtlas g} {x y : M}

/-- Relabeling a leaf along an equality of base points preserves distances. -/
noncomputable def relabel (A : PathAtlas g) (h : x = y) : OrbitLeaf A x ≃ᵢ OrbitLeaf A y :=
  h ▸ IsometryEquiv.refl (OrbitLeaf A x)

@[simp] theorem relabel_pt (h : x = y) (p : OrbitLeaf A x) : (relabel A h p).pt = p.pt := by
  subst y
  rfl

/-- The inverse iterate with its natural target base point. -/
noncomputable def back (A : PathAtlas g) (x : M) (k : ℕ) :
    OrbitLeaf A x ≃ₜ OrbitLeaf A (g.symm^[k] x) :=
  let h := (show LeftInverse (⇑g) (⇑g.symm) from g.right_inv).iterate k x
  (relabel A h.symm).toHomeomorph.trans (iterate A (g.symm^[k] x) k).symm

@[simp] theorem back_pt (k : ℕ) (p : OrbitLeaf A x) :
    (back A x k p).pt = g.symm^[k] p.pt := by
  simp only [back, Homeomorph.trans_apply, iterate_symm_pt,
    IsometryEquiv.coe_toHomeomorph, relabel_pt]

@[simp] theorem back_symm_pt (k : ℕ) (p : OrbitLeaf A (g.symm^[k] x)) :
    ((back A x k).symm p).pt = g^[k] p.pt := by
  have he := back_pt k ((back A x k).symm p)
  rw [Homeomorph.apply_symm_apply] at he
  rw [he, (show LeftInverse (⇑g) (⇑g.symm) from g.right_inv).iterate k]

@[simp] theorem back_center (A : PathAtlas g) (x : M) (k : ℕ) :
    back A x k (center A x) = center A (g.symm^[k] x) :=
  OrbitLeaf.ext (back_pt _ _)

@[simp] theorem back_zero (A : PathAtlas g) (x : M) (p : OrbitLeaf A x) :
    back A x 0 p = p := OrbitLeaf.ext (back_pt _ _)

theorem back_initial (A : PathAtlas g) (x : M) : Isometry (back A x 0) :=
  Isometry.of_dist_eq fun p q => by rw [back_zero,back_zero]; rfl

/-- One inverse step pays the ambient inverse Lipschitz constant, including
when the two points are far apart in their leaf. -/
theorem back_expand (k : ℕ) (p q : OrbitLeaf A x) :
    dist (back A x (k+1) p) (back A x (k+1) q) ≤
      A.H * dist (back A x k p) (back A x k q) := by
  apply dist_le
  apply Reach.pull _ A.nonneg dist_nonneg A.H_ge A.product A.inverse
  rw [back_pt,back_pt,iterate_succ_apply',iterate_succ_apply',
    g.apply_symm_apply,g.apply_symm_apply,← back_pt (A := A) (x := x) k p,
    ← back_pt (A := A) (x := x) k q]
  exact reach_dist _ _

theorem back_contract (k : ℕ) (p q : OrbitLeaf A (g.symm^[k] x)) :
    dist ((back A x k).symm p) ((back A x k).symm q) ≤ A.θ ^ k * dist p q := by
  apply dist_le
  rw [back_symm_pt, back_symm_pt, ← iterate_pt k p, ← iterate_pt k q]
  exact (reach_dist _ _).mono A.nonneg (iterate_contract k p q)

end OneSided.OrbitLeaf
