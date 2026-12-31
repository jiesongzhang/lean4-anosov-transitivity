module

public import OneSided.MalcevRepChart
import Mathlib.Tactic.Linarith

/-!
# A half-open fundamental cube in triangular coordinates

For a triangular map, changing one input by an integer leaves every
earlier output unchanged and shifts the corresponding output by the
same amount. Rounding the outputs in order therefore places a point
in the half-open unit cube, with a unique integral input. Apply this
to multiplication by a fixed group element.
-/

@[expose] public section
noncomputable section
namespace OneSided.MalcevRep
open Function Set

variable {n : ℕ}

/-- The half-open unit cube, with no exceptional boundary points. -/
def cube (n : ℕ) : Set (Vec n) := {x | ∀ i, x i ∈ Ico (0 : ℝ) 1}

theorem Tri.reduce {f : Vec n → Vec n} (h : Tri f) :
    ∃! z, Integral z ∧ f z ∈ cube n := by
  have aux (k : ℕ) (hk : k ≤ n) :
      ∃ z, Integral z ∧ ∀ j : Fin n, j.val < k → f z j ∈ Ico (0 : ℝ) 1 := by
    induction k with
    | zero => exact ⟨0,integral_zero,fun j hj => (Nat.not_lt_zero j.val hj).elim⟩
    | succ k ih =>
      obtain ⟨z,hz,hr⟩ := ih (by omega)
      let i : Fin n := ⟨k,hk⟩
      let m := ⌊f z i⌋
      let w := update z i (z i - (m : ℝ))
      have uw : w i = z i - (m : ℝ) := update_self _ _ _
      have e : Before i w z := fun j hj => update_of_ne hj.ne _ _
      refine ⟨w,?_,?_⟩
      · intro j
        obtain ⟨a,ha⟩ := hz j
        by_cases he : j = i
        · subst j
          exact ⟨a-m,by rw [uw,ha,Int.cast_sub]⟩
        · exact ⟨a,(update_of_ne he _ _).trans ha⟩
      · intro j hj
        have hji : j ≤ i := Nat.le_of_lt_succ hj
        have eq := h j w z (fun l hl => e l (hl.trans_le hji))
        rcases hji.eq_or_lt with rfl|hlt
        · rw [uw] at eq
          have h1 : (m:ℝ) ≤ f z i := Int.floor_le _
          have h2 : f z i < m + (1:ℝ) := Int.lt_floor_add_one _
          exact ⟨by linarith,by linarith⟩
        · rw [e _ hlt] at eq
          rw [sub_left_injective eq]
          exact hr _ hlt
  obtain ⟨z,hz,hr⟩ := aux n le_rfl
  refine ⟨z,⟨hz,fun i => hr i i.isLt⟩,?_⟩
  rintro w ⟨hw,hwr⟩
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have h' := h i w z (fun j hj => ih j hj)
    obtain ⟨a,ha⟩ := hw i
    obtain ⟨b,hb⟩ := hz i
    obtain ⟨h1,h2⟩ := hr i i.isLt
    obtain ⟨h3,h4⟩ := hwr i
    have lt : (a:ℝ) < (b:ℝ) + 1 := by linarith
    have gt : (b:ℝ) < (a:ℝ) + 1 := by linarith
    have : a < b + 1 := by exact_mod_cast lt
    have : b < a + 1 := by exact_mod_cast gt
    rw [ha,hb,show a = b from by omega]

namespace Point
variable {M : RealLaw n}

/-- A subgroup with integer coordinates translates the cube into a
partition of the entire nilpotent group. -/
theorem reduce (N : Subgroup (Point M)) (hN : (N : Set (Point M)) =
    Point.val ⁻¹' {x : Vec n | Integral x}) (x : Point M) :
    ∃! z : N, (z.val * x).val ∈ cube n := by
  have h (a : Point M) : a ∈ N ↔ Integral a.val := by
    change a ∈ (N : Set (Point M)) ↔ _
    rw [hN]
    rfl
  obtain ⟨v,⟨hv,hr⟩,hu⟩ := (M.left x.val).reduce
  exact ⟨⟨⟨v⟩,(h _).mpr hv⟩,hr,fun z hz =>
    Subtype.ext (Point.ext (hu z.val.val ⟨(h _).mp z.property,hz⟩))⟩

theorem cocompact {Γ : Type*} [Group Γ] (i : Γ →* Point M)
    (hi : (i.range : Set (Point M)) = Point.val ⁻¹' {x : Vec n | Integral x}) :
    ∃ K : Set (Point M), IsCompact K ∧ ∀ y, ∃ a, ∃ x ∈ K, i a * x = y := by
  let S := univ.pi (fun _ : Fin n => Icc (0 : ℝ) 1)
  have hS : IsCompact S := isCompact_univ_pi (fun _ => isCompact_Icc)
  refine ⟨(coords M).symm '' S,hS.image (coords M).symm.continuous,fun y => ?_⟩
  obtain ⟨z,hz,-⟩ := reduce i.range hi y
  obtain ⟨a,ha⟩ := z.property
  refine ⟨a⁻¹,z.val*y,⟨(z.val*y).val,fun j _ =>
    ⟨(hz j).1,(hz j).2.le⟩,rfl⟩,?_⟩
  rw [map_inv,ha,inv_mul_cancel_left]

end Point

theorem Coordinates.embed_cocompact {Γ : Type*} [Group Γ]
    (C : Coordinates (⊤ : Subgroup Γ)) :
    ∃ K : Set (Point C.realLaw), IsCompact K ∧ ∀ y, ∃ a, ∃ x ∈ K, C.embed a * x = y :=
  Point.cocompact C.embed C.embed_range

end OneSided.MalcevRep
