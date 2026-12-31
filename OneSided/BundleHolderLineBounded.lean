module

public import OneSided.SpectrumBridgeGlobalShadow
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# The forward bounded subspace of a linear map

Uniform boundedness turns pointwise bounded orbits on a subspace into
a uniform bound there. A map commuting with a positive power preserves
the subspace, by splitting the forward times into residue classes.
-/

@[expose] public section
noncomputable section
open Function Filter Topology Module
namespace OneSided.TorusLine

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem pow_apply (A : X ≃L[ℝ] X) (n : ℕ) (v : X) : (A^n) v = A^[n] v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',iterate_succ_apply',← ih]
    rfl

def bounded (A : X ≃L[ℝ] X) : Submodule ℝ X where
  carrier := {x | ∃ C : ℝ, ∀ n : ℕ, ‖(A^n) x‖ ≤ C}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro x y ⟨C,hC⟩ ⟨D,hD⟩
    refine ⟨C+D,fun n => ?_⟩
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (hC n) (hD n))
  smul_mem' := by
    rintro a x ⟨C,hC⟩
    refine ⟨‖a‖*C,fun n => ?_⟩
    rw [map_smul,norm_smul]
    exact mul_le_mul_of_nonneg_left (hC n) (norm_nonneg _)

theorem mem_iff (A : X ≃L[ℝ] X) (v : X) :
    v ∈ bounded A ↔ ∃ C : ℝ, ∀ n : ℕ, ‖(A^n) v‖ ≤ C := Iff.rfl

theorem uniform_bound [FiniteDimensional ℝ X] (A : X ≃L[ℝ] X) :
    ∃ K : ℝ, 0 < K ∧ ∀ v : bounded A, ∀ n : ℕ, ‖A^[n] v.val‖ ≤ K * ‖v‖ := by
  let F (n : ℕ) := (A^n).toContinuousLinearMap.comp (bounded A).subtypeL
  obtain ⟨K,hK⟩ := banach_steinhaus (g := F) (fun x => x.property)
  refine ⟨max 1 K,lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun v n => ?_⟩
  rw [← pow_apply]
  exact ((F n).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right ((hK n).trans (le_max_right _ _)) (norm_nonneg _))

theorem mem_of_multiple {A : X ≃L[ℝ] X} {x : X} {m : ℕ} (hm : 0 < m)
    (h : ∃ C : ℝ, ∀ k : ℕ, ‖(A^(m*k)) x‖ ≤ C) : x ∈ bounded A := by
  obtain ⟨C,hC⟩ := h
  let B (i : ℕ) := ‖(A^i).toContinuousLinearMap‖ * C
  obtain ⟨D,hD⟩ := (Finset.range m).finite_toSet.image B |>.bddAbove
  refine ⟨D,fun n => ?_⟩
  have hd : B (n % m) ≤ D := hD ⟨n % m,Finset.mem_range.mpr (Nat.mod_lt n hm),rfl⟩
  apply le_trans _ hd
  conv_lhs => rw [← Nat.mod_add_div n m,pow_add]
  exact (((A^(n%m)).toContinuousLinearMap).le_opNorm ((A^(m*(n/m))) x)).trans
    (mul_le_mul_of_nonneg_left (hC (n/m)) (norm_nonneg _))

theorem map_bounded {A B : X ≃L[ℝ] X} {m : ℕ} (hm : 0 < m)
    (h : ∀ x, B (A^[m] x) = A^[m] (B x)) {v : X} (hv : v ∈ bounded A) :
    B v ∈ bounded A := by
  obtain ⟨C,hC⟩ := hv
  refine mem_of_multiple hm ⟨‖B.toContinuousLinearMap‖ * C,fun k => ?_⟩
  have hc : Function.Commute (⇑B) (A^[m]) := h
  rw [pow_apply,iterate_mul,← hc.iterate_right k v,← iterate_mul,← pow_apply]
  exact (B.toContinuousLinearMap.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))

theorem commute_inverse {A B : X ≃L[ℝ] X} {m : ℕ}
    (h : ∀ x, B (A^[m] x) = A^[m] (B x)) (x : X) :
    B (A.symm^[m] x) = A.symm^[m] (B x) := by
  have hi : LeftInverse (⇑A) (⇑A.symm) := A.apply_symm_apply
  apply (A.injective.iterate m)
  rw [← h,hi.iterate m,hi.iterate m]

end OneSided.TorusLine
