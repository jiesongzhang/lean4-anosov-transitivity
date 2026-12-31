module

public import OneSided.JordanBlocks
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic.Abel

/-!
# The four-dimensional block automorphism

The ambient space is the orthogonal sum of two Euclidean planes. Each
eigenline of C gives a two-dimensional invariant plane for the lift.
-/

@[expose] public section
noncomputable section
namespace OneSided.Jordan
open Function Module

abbrev Space := WithLp 2 (Plane × Plane)

def pair (x y : Plane) : Space := WithLp.toLp 2 (x,y)
@[simp] theorem pair_fst (x y : Plane) : (pair x y).fst = x := rfl
@[simp] theorem pair_snd (x y : Plane) : (pair x y).snd = y := rfl

theorem space_ext {x y : Space} (h : x.fst = y.fst) (h' : x.snd = y.snd) : x = y :=
  (WithLp.equiv 2 (Plane × Plane)).injective (Prod.ext h h')

theorem rank_four : finrank ℝ Space = 4 := by
  rw [(WithLp.linearEquiv 2 ℝ (Plane × Plane)).finrank_eq, finrank_prod]
  simp [Plane]

variable (C : Plane ≃L[ℝ] Plane)

/-- The ambient action (x,y) ↦ (Cx+y,Cy). -/
def lift : Space ≃L[ℝ] Space :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => pair (C z.fst + z.snd) (C z.snd)
      invFun := fun z => pair (C.symm (z.fst - C.symm z.snd)) (C.symm z.snd)
      map_add' := by intro x y; apply space_ext <;> simp; abel
      map_smul' := by intro a x; apply space_ext <;> simp [smul_add]
      left_inv := by intro x; apply space_ext <;> simp
      right_inv := by intro x; apply space_ext <;> simp }

theorem lift_apply (z : Space) : lift C z = pair (C z.fst + z.snd) (C z.snd) := rfl
theorem inverse_apply (z : Space) :
    (lift C).symm z = pair (C.symm (z.fst - C.symm z.snd)) (C.symm z.snd) := rfl

/-- Two copies of the same eigenline. -/
def frame (v : Plane) : Plane →ₗ[ℝ] Space where
  toFun x := pair (x 0 • v) (x 1 • v)
  map_add' x y := by apply space_ext <;> simp [add_smul]
  map_smul' a x := by apply space_ext <;> simp [smul_smul]

theorem frame_apply (v x : Plane) : frame v x = pair (x 0 • v) (x 1 • v) := rfl

theorem frame_norm (v x : Plane) : ‖frame v x‖ = ‖v‖ * ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity),WithLp.prod_norm_sq_eq_of_L2,
    frame_apply,pair_fst,pair_snd,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    mul_pow,mul_pow,mul_pow,sq_abs,sq_abs,norm_sq x]
  ring

def axis (v : Plane) : Submodule ℝ Space := LinearMap.range (frame v)

variable {v w : Plane} {r s : ℝ}

theorem frame_inj (hv : v ≠ 0) : Injective (frame v) := by
  intro x y h
  have hz : ‖v‖ * ‖x-y‖ = 0 := by rw [← frame_norm,map_sub,h,sub_self,norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (norm_ne_zero_iff.mpr hv)))

theorem rank_axis (hv : v ≠ 0) : finrank ℝ (axis v) = 2 := by
  rw [axis,LinearMap.finrank_range_of_inj (frame_inj hv)]
  simp [Plane]

theorem invariant (hr : 0 < r) (hv : C v = r • v) (x : Plane) :
    lift C (frame v x) = frame v (step hr x) := by
  rw [lift_apply,frame_apply,frame_apply,step_apply]
  apply space_ext <;> simp [hv,smul_smul,add_smul,mul_comm]

theorem invariant_iterate (hr : 0 < r) (hv : C v = r • v) (n : ℕ) (x : Plane) :
    (lift C)^[n] (frame v x) = frame v (power hr n x) := by
  induction n with
  | zero => rw [power_zero,iterate_zero_apply]
  | succ n ih => rw [iterate_succ_apply',ih,invariant C hr hv,power_succ]

theorem complementary (hv : v ≠ 0) (hw : w ≠ 0) (hr : C v = r • v)
    (hs : C w = s • w) (hne : r ≠ s) : IsCompl (axis v) (axis w) := by
  have unique (x : Plane) (a b : ℝ) (h : x = a • v) (h' : x = b • w) : x = 0 := by
    have hr' : C x = r • x := by rw [h,map_smul,hr,smul_comm]
    have hs' : C x = s • x := by rw [h',map_smul,hs,smul_comm]
    have hz : (r-s) • x = 0 := by rw [sub_smul,← hr',← hs',sub_self]
    exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)
  have hi : axis v ⊓ axis w = ⊥ := by
    apply bot_unique
    rintro x ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    rw [Submodule.mem_bot]
    apply space_ext
    · exact unique x.fst (a 0) (b 0) (congrArg WithLp.fst ha.symm) (congrArg WithLp.fst hb.symm)
    · exact unique x.snd (a 1) (b 1) (congrArg WithLp.snd ha.symm) (congrArg WithLp.snd hb.symm)
  refine IsCompl.of_eq hi (Submodule.eq_top_of_finrank_eq ?_)
  have d := Submodule.finrank_sup_add_finrank_inf_eq (axis v) (axis w)
  rw [hi,finrank_bot,add_zero,rank_axis hv,rank_axis hw] at d
  rw [rank_four,d]

end OneSided.Jordan
