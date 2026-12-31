module

public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The spectral count for a real invariant splitting

A complex root of the characteristic polynomial of a real linear map
gives a nonzero complex-valued real-linear functional on the original
space. Testing this functional along orbits distinguishes contracting
and expanding subspaces without choosing any generalized eigenbasis.
-/

@[expose] public section
noncomputable section
open Function Module Filter Topology
open scoped TensorProduct
namespace OneSided.RootCount

section Dual
variable {M : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]

private theorem charpoly_dual (T : End ℂ M) : T.dualMap.charpoly = T.charpoly := by
  classical
  let b := Module.Free.chooseBasis ℂ M
  let _ : Fintype (Module.Free.ChooseBasisIndex ℂ M) :=
    Module.Free.ChooseBasisIndex.fintype ℂ M
  rw [← T.charpoly_toMatrix b, ← T.dualMap.charpoly_toMatrix b.dualBasis]
  rw [LinearMap.dualMap_def, LinearMap.toMatrix_transpose, Matrix.charpoly_transpose]

end Dual

section Linear
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- All roots are detected by complex-valued linear forms on the real space. -/
theorem eigenform (T : End ℝ V) {z : ℂ} (hz : (T.charpoly.map (algebraMap ℝ ℂ)).IsRoot z) :
    ∃ l : V →ₗ[ℝ] ℂ, (∃ x, l x ≠ 0) ∧ ∀ x, l (T x) = z * l x := by
  rw [← T.charpoly_baseChange ℂ, ← charpoly_dual, ← End.hasEigenvalue_iff_isRoot_charpoly] at hz
  obtain ⟨u,hu⟩ := hz.exists_hasEigenvector
  let l := (u.restrictScalars ℝ).comp (TensorProduct.mk ℝ ℂ V 1)
  refine ⟨l, ?_, fun x => ?_⟩
  · by_contra! h
    apply hu.2
    refine LinearMap.ext fun v => ?_
    change u v = 0
    refine v.inductionOn ?_ ?_
    · intro a x
      have hx : u ((1 : ℂ) ⊗ₜ[ℝ] x) = 0 := h x
      have ha : a ⊗ₜ[ℝ] x = a • ((1 : ℂ) ⊗ₜ[ℝ] x) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [ha, map_smul, hx, smul_zero]
    · intro a b ha hb
      rw [map_add, ha, hb, add_zero]
  · change u ((1 : ℂ) ⊗ₜ[ℝ] T x) = z * u ((1 : ℂ) ⊗ₜ[ℝ] x)
    rw [← LinearMap.baseChange_tmul]
    exact LinearMap.congr_fun hu.apply_eq_smul ((1 : ℂ) ⊗ₜ[ℝ] x)

private theorem shrinks_somewhere (T : End ℝ V)
    (ht : ∀ x, Tendsto (fun n : ℕ => T^[n] x) atTop (𝓝 0))
    (l : V →ₗ[ℝ] ℂ) (hl : ∃ x, l x ≠ 0) : ∃ y, ‖l (T y)‖ < ‖l y‖ := by
  obtain ⟨x,hx⟩ := hl
  have hc : Tendsto (fun n : ℕ => ‖l (T^[n] x)‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, map_zero, norm_zero] using
      ((l.continuous_of_finiteDimensional.tendsto 0).comp (ht x)).norm
  obtain ⟨n,hn⟩ := (hc.eventually_lt_const (norm_pos_iff.mpr hx)).exists
  by_contra! h
  have hb (i : ℕ) : ‖l x‖ ≤ ‖l (T^[i] x)‖ := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      rw [iterate_succ_apply']
      exact ih.trans (h _)
  exact hn.not_ge (hb n)

theorem contracting_root (T : End ℝ V)
    (ht : ∀ x, Tendsto (fun n : ℕ => T^[n] x) atTop (𝓝 0))
    {z : ℂ} (hz : (T.charpoly.map (algebraMap ℝ ℂ)).IsRoot z) : ‖z‖ < 1 := by
  obtain ⟨l,hl,he⟩ := eigenform T hz
  obtain ⟨y,hy⟩ := shrinks_somewhere T ht l hl
  rw [he,norm_mul] at hy
  exact lt_of_not_ge fun h => hy.not_ge (le_mul_of_one_le_left (norm_nonneg _) h)

theorem expanding_root (T R : End ℝ V) (h : LeftInverse T R)
    (hr : ∀ x, Tendsto (fun n : ℕ => R^[n] x) atTop (𝓝 0))
    {z : ℂ} (hz : (T.charpoly.map (algebraMap ℝ ℂ)).IsRoot z) : 1 < ‖z‖ := by
  obtain ⟨l,hl,he⟩ := eigenform T hz
  obtain ⟨y,hy⟩ := shrinks_somewhere R hr l hl
  have e := he (R y)
  rw [h y] at e
  rw [e,norm_mul] at hy
  exact lt_of_not_ge fun h' => hy.not_ge (mul_le_of_le_one_left (norm_nonneg _) h')

end Linear

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem factorization (T : End ℝ V) {P Q : Submodule ℝ V} (hc : IsCompl P Q)
    (hp : ∀ x ∈ P, T x ∈ P) (hq : ∀ x ∈ Q, T x ∈ Q) :
    T.charpoly = (T.restrict hp).charpoly * (T.restrict hq).charpoly := by
  let e := Submodule.prodEquivOfIsCompl P Q hc
  have he : (T.restrict hp).prodMap (T.restrict hq) = e.symm.conj T := by
    apply LinearMap.ext
    intro v
    apply e.injective
    change e ((T.restrict hp).prodMap (T.restrict hq) v) = e (e.symm (T (e v)))
    rw [e.apply_symm_apply]
    exact (map_add T (v.1 : V) (v.2 : V)).symm
  rw [← e.symm.charpoly_conj T, ← he, LinearMap.charpoly_prodMap]

private theorem roots_size (T : End ℝ V) :
    (T.charpoly.map (algebraMap ℝ ℂ)).roots.card = finrank ℝ V := by
  rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, Polynomial.natDegree_map,
    LinearMap.charpoly_natDegree]

omit [FiniteDimensional ℝ V] in
private theorem forward_mem (L : V ≃L[ℝ] V) {P : Submodule ℝ V}
    (hp : ∀ x, x ∈ P ↔ Tendsto (fun n : ℕ => L^[n] x) atTop (𝓝 0)) :
    ∀ x ∈ P, L x ∈ P := by
  intro x hx
  apply (hp _).mpr
  have h := (hp x).mp hx
  rw [← tendsto_add_atTop_iff_nat 1] at h
  simpa only [iterate_succ_apply] using h

omit [FiniteDimensional ℝ V] in
private theorem inverse_mem (L : V ≃L[ℝ] V) {P : Submodule ℝ V}
    (hp : ∀ x, x ∈ P ↔ Tendsto (fun n : ℕ => L^[n] x) atTop (𝓝 0)) :
    ∀ x ∈ P, L.symm x ∈ P := by
  intro x hx
  apply (hp _).mpr
  rw [← tendsto_add_atTop_iff_nat 1]
  simp only [iterate_succ_apply, L.apply_symm_apply]
  exact (hp x).mp hx

omit [FiniteDimensional ℝ V] in
private theorem on_subspace (L : V ≃L[ℝ] V) {P : Submodule ℝ V}
    (hp : ∀ x, x ∈ P ↔ Tendsto (fun n : ℕ => L^[n] x) atTop (𝓝 0)) (x : P) :
    Tendsto (fun n : ℕ => (L.toLinearEquiv.toLinearMap.restrict (forward_mem L hp))^[n] x)
      atTop (𝓝 0) := by
  let F := L.toLinearEquiv.toLinearMap.restrict (forward_mem L hp)
  have he (i : ℕ) : (F^[i] x).val = L^[i] x.val := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [iterate_succ_apply', iterate_succ_apply', ← ih]
      rfl
  apply tendsto_subtype_rng.mpr
  change Tendsto (fun i : ℕ => (F^[i] x).val) atTop (𝓝 (0 : V))
  simp only [he]
  exact (hp _).mp x.property

/-- Counts with multiplicity. Neither diagonalizability nor any rate of
contraction is required. -/
theorem count_roots (L : V ≃L[ℝ] V) {P Q : Submodule ℝ V} (hc : IsCompl P Q)
    (hp : ∀ x, x ∈ P ↔ Tendsto (fun n : ℕ => L^[n] x) atTop (𝓝 0))
    (hq : ∀ x, x ∈ Q ↔ Tendsto (fun n : ℕ => L.symm^[n] x) atTop (𝓝 0)) :
    let p := L.toLinearEquiv.toLinearMap.charpoly.map (algebraMap ℝ ℂ)
    (p.roots.filter (fun z => ‖z‖ < 1)).card = finrank ℝ P ∧
    (p.roots.filter (fun z => 1 < ‖z‖)).card = finrank ℝ Q := by
  let F := L.toLinearEquiv.toLinearMap
  let A := F.restrict (forward_mem L hp)
  let B := F.restrict (inverse_mem L.symm hq)
  let R := L.symm.toLinearEquiv.toLinearMap.restrict (forward_mem L.symm hq)
  let p := A.charpoly.map (algebraMap ℝ ℂ)
  let q := B.charpoly.map (algebraMap ℝ ℂ)
  have hi : LeftInverse B R := fun x => Subtype.ext (L.apply_symm_apply x.val)
  have h₁ : ∀ z ∈ p.roots, ‖z‖ < 1 := fun _ hz =>
    contracting_root A (on_subspace L hp) (Polynomial.mem_roots'.mp hz).2
  have h₂ : ∀ z ∈ q.roots, 1 < ‖z‖ := fun _ hz =>
    expanding_root B R hi (on_subspace L.symm hq) (Polynomial.mem_roots'.mp hz).2
  have he : F.charpoly.map (algebraMap ℝ ℂ) = p * q := by
    rw [factorization F hc (forward_mem L hp) (inverse_mem L.symm hq), Polynomial.map_mul]
  have hn : p * q ≠ 0 := by
    rw [← he]
    exact (F.charpoly_monic.map (algebraMap ℝ ℂ)).ne_zero
  change (((F.charpoly.map (algebraMap ℝ ℂ)).roots.filter (fun z => ‖z‖ < 1)).card = _) ∧
    (((F.charpoly.map (algebraMap ℝ ℂ)).roots.filter (fun z => 1 < ‖z‖)).card = _)
  have h₃ : q.roots.filter (fun z => ‖z‖ < 1) = 0 :=
    Multiset.filter_eq_nil.mpr fun z hz => (h₂ z hz).not_gt
  have h₄ : p.roots.filter (fun z => 1 < ‖z‖) = 0 :=
    Multiset.filter_eq_nil.mpr fun z hz => (h₁ z hz).not_gt
  rw [he, Polynomial.roots_mul hn, Multiset.filter_add, Multiset.filter_add,
    Multiset.filter_eq_self.mpr h₁, Multiset.filter_eq_self.mpr h₂,
    h₃, h₄, add_zero, zero_add]
  exact ⟨roots_size A, roots_size B⟩

end OneSided.RootCount
