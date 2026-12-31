module

public import OneSided.BundleHolderLineLattice
public import OneSided.TorusHolonomy

/-!
# A nontrivial free affine transformation has an integral fixed direction

The affine map has no fixed point, so its linear part must have a fixed
vector. Summation over a period is a nonzero operator taking the lattice
into its fixed subspace, which consequently contains a nonzero lattice
point.
-/

@[expose] public section
noncomputable section
open Function Module
namespace OneSided.TorusLine

variable {n : ℕ} {B : RealCoords n ≃L[ℝ] RealCoords n}

theorem linear_eq_of_lattice {F G : End ℝ (RealCoords n)}
    (h : ∀ x : RealCoords n, IntegerPoint x → F x = G x) : F = G := by
  apply (Pi.basisFun ℝ (Fin n)).ext
  intro j
  apply h
  intro i
  refine ⟨if i=j then 1 else 0,?_⟩
  simp [Pi.basisFun_apply,Pi.single_apply]

theorem linear_fixed {v : RealCoords n} (h : ∀ x, B x + v ≠ x) :
    ∃ w : RealCoords n, w ≠ 0 ∧ B w = w := by
  let F := LinearMap.id (R := ℝ) (M := RealCoords n) - B.toLinearEquiv.toLinearMap
  by_contra! hf
  have hi : Injective F := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hn
    apply hf x hn
    exact (sub_eq_zero.mp (show x - B x = 0 from hx)).symm
  obtain ⟨x,hx⟩ := LinearMap.injective_iff_surjective.mp hi v
  apply h x
  change x - B x = v at hx
  rw [← hx,add_sub_cancel]

def average (B : RealCoords n ≃L[ℝ] RealCoords n) (k : ℕ) : End ℝ (RealCoords n) :=
  ∑ j ∈ Finset.range k, (B^j).toLinearEquiv.toLinearMap

theorem average_apply (k : ℕ) (x : RealCoords n) :
    average B k x = ∑ j ∈ Finset.range k, B^[j] x := by
  unfold average
  rw [LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun j _ => pow_apply B j x

theorem average_integer (hB : ∀ x, IntegerPoint (B x) ↔ IntegerPoint x)
    (k : ℕ) {x : RealCoords n} (hx : IntegerPoint x) : IntegerPoint (average B k x) := by
  have h (j : ℕ) : IntegerPoint (B^[j] x) := by
    induction j with
    | zero => exact hx
    | succ j ih => rw [iterate_succ_apply',hB]; exact ih
  rw [average_apply]
  induction k with
  | zero => simp [IntegerPoint]
  | succ k ih => rw [Finset.sum_range_succ]; exact integer_add ih (h k)

theorem average_fixed {k : ℕ} (h : ∀ x, B^[k] x = x) (x : RealCoords n) :
    B (average B k x) = average B k x := by
  rw [average_apply,map_sum]
  have he := Finset.sum_range_succ' (fun j => B^[j] x) k
  rw [Finset.sum_range_succ,h x] at he
  exact add_right_cancel (by simpa only [iterate_succ_apply',iterate_zero_apply] using he.symm :
    (∑ i ∈ Finset.range k, B (B^[i] x)) + x = (∑ i ∈ Finset.range k, B^[i] x) + x)

theorem integer_fixed (hB : ∀ x, IntegerPoint (B x) ↔ IntegerPoint x) {k : ℕ}
    (hk : 0 < k) (h : ∀ x, B^[k] x = x) {v : RealCoords n} (hv : ∀ x, B x + v ≠ x) :
    ∃ w : RealCoords n, IntegerPoint w ∧ w ≠ 0 ∧ B w = w := by
  obtain ⟨x,hx,hx'⟩ := linear_fixed hv
  have hne : average B k ≠ 0 := by
    intro hz
    have he : average B k x = (k : ℝ) • x := by
      rw [average_apply]
      have hf (i : ℕ) : B^[i] x = x := (show IsFixedPt (⇑B) x from hx').iterate i
      simp only [hf,Finset.sum_const,
        Finset.card_range,Nat.cast_smul_eq_nsmul]
    rw [hz,LinearMap.zero_apply] at he
    exact (smul_ne_zero (Nat.cast_ne_zero.mpr hk.ne') hx) he.symm
  by_contra! hn
  apply hne
  apply linear_eq_of_lattice
  intro y hy
  by_contra hz
  exact hn _ (average_integer hB k hy) hz (average_fixed h y)

end OneSided.TorusLine
