module

public import OneSided.SpectrumBridgeLinear
public import OneSided.StableRoots
public import OneSided.CoarseDynamics
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Hyperbolicity excludes bounded complete linear orbits

A bounded complete orbit belongs to a shift-invariant complex vector
space. Evaluation at zero is injective, so this space is finite
dimensional. If nonzero it contains an eigenvector of the shift. Its
supremum norm forces the eigenvalue to have modulus one.
-/

@[expose] public section

open Function Module Set
namespace OneSided.SpectrumBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- All bounded full orbits, with their ordinary pointwise operations. -/
def solutions (A : End ℂ E) : Submodule ℂ (ℤ → E) where
  carrier := {u | (∀ n, A (u n) = u (n+1)) ∧ ∃ C : ℝ, ∀ n, ‖u n‖ ≤ C}
  zero_mem' := ⟨fun _ => map_zero _,0,fun _ => (norm_zero).le⟩
  add_mem' := by
    rintro u v ⟨hu,C,hC⟩ ⟨hv,D,hD⟩
    exact ⟨fun n => by rw [Pi.add_apply,map_add,hu,hv]; rfl,
      C+D,fun n => (norm_add_le _ _).trans (add_le_add (hC n) (hD n))⟩
  smul_mem' := by
    rintro c u ⟨hu,C,hC⟩
    refine ⟨fun n => by rw [Pi.smul_apply,map_smul,hu]; rfl,‖c‖*C,fun n => ?_⟩
    rw [Pi.smul_apply,norm_smul]
    exact mul_le_mul_of_nonneg_left (hC n) (norm_nonneg _)

variable (A : End ℂ E)

private theorem eval_inj (ha : Injective A) :
    Injective (fun u : solutions A => u.val 0) := by
  intro u v he
  apply Subtype.ext
  funext n
  induction n using Int.induction_on with
  | zero => exact he
  | succ i ih => rw [← u.property.1,← v.property.1,ih]
  | pred i ih =>
    apply ha
    rw [u.property.1,v.property.1,sub_add_cancel,ih]

private def shift : End ℂ (solutions A) where
  toFun u := ⟨fun n => u.val (n+1),by
    obtain ⟨C,hC⟩ := u.property.2
    exact ⟨fun n => u.property.1 (n+1),C,fun n => hC _⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem modulus {u : ℤ → E} {z : ℂ} (hu : u 0 ≠ 0)
    (h : ∀ n, u (n+1) = z • u n) (hb : ∃ C, ∀ n, ‖u n‖ ≤ C) : ‖z‖ = 1 := by
  let M := ⨆ n, ‖u n‖
  have hh : BddAbove (range fun n => ‖u n‖) := by
    obtain ⟨C,hC⟩ := hb
    exact ⟨C,by rintro _ ⟨n,rfl⟩; exact hC n⟩
  have hM (n) : ‖u n‖ ≤ M := le_ciSup hh n
  have hp := (norm_pos_iff.mpr hu).trans_le (hM 0)
  have hz : 0 < ‖z‖ := by
    apply norm_pos_iff.mpr
    intro he
    have hx := h (-1)
    rw [he,zero_smul,neg_add_cancel] at hx
    exact hu hx
  have h₁ : M ≤ ‖z‖ * M := by
    apply ciSup_le
    intro n
    have hx := h (n-1)
    rw [sub_add_cancel] at hx
    rw [hx,norm_smul]
    exact mul_le_mul_of_nonneg_left (hM _) hz.le
  have h₂ : ‖z‖ * M ≤ M := by
    apply (le_div_iff₀' hz).mp
    apply ciSup_le
    intro n
    rw [le_div_iff₀' hz,← norm_smul,← h]
    exact hM _
  exact mul_right_cancel₀ hp.ne' ((le_antisymm h₂ h₁).trans (one_mul M).symm)

theorem bounded_zero [FiniteDimensional ℂ E] (ha : Injective A)
    (hA : ∀ z, A.HasEigenvalue z → ‖z‖ ≠ 1)
    {u : ℤ → E} (h : ∀ n, A (u n) = u (n+1)) (hb : ∃ C, ∀ n, ‖u n‖ ≤ C) :
    u 0 = 0 := by
  by_contra h₀
  let v : solutions A := ⟨u,h,hb⟩
  let e : solutions A →ₗ[ℂ] E :=
    { toFun := fun w => w.val 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hi : Injective e := eval_inj A ha
  have : FiniteDimensional ℂ (solutions A) := FiniteDimensional.of_injective e hi
  have : Nontrivial (solutions A) := ⟨v,0,fun he => h₀ (congrArg e he)⟩
  obtain ⟨z,hz⟩ := (shift A).exists_eigenvalue
  obtain ⟨w,hw⟩ := hz.exists_hasEigenvector
  have hn : w.val 0 ≠ 0 := fun he => hw.2 (hi he)
  have hs (n) : w.val (n+1) = z • w.val n :=
    congrFun (congrArg Subtype.val hw.apply_eq_smul) n
  have he : A.HasEigenvalue z := End.hasEigenvalue_of_hasEigenvector
    ⟨End.mem_eigenspace_iff.mpr ((w.property.1 0).trans (hs 0)),hn⟩
  exact hA z he (modulus hn hs w.property.2)

end OneSided.SpectrumBridge
