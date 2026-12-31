module

public import OneSided.MalcevRepSummation
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.LinearCombination

/-!
# Triangular polynomial maps and their real interpolation

Each output coordinate differs from the input coordinate by a function
of strictly earlier inputs. Solve the difference equation one coordinate
at a time, retaining polynomial dependence on the initial data.
-/

@[expose] public section
noncomputable section
namespace OneSided.MalcevRep
open Function

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Before (i : Fin n) (x y : Vec n) : Prop := ∀ j < i, x j = y j

def Tri (f : Vec n → Vec n) : Prop :=
  ∀ i x y, Before i x y → f x i - x i = f y i - y i

namespace Tri

variable {f g : Vec n → Vec n}

theorem agree (h : Tri f) {i : Fin n} {x y : Vec n} (he : Before i x y) :
    Before i (f x) (f y) := by
  intro j hj
  have hj' := h j x y (fun k hk => he k (hk.trans hj))
  rw [he j hj] at hj'
  exact sub_left_injective hj'

theorem comp (h : Tri f) (k : Tri g) : Tri (fun x => f (g x)) := by
  intro i x y e
  have h₁ := h i _ _ (k.agree e)
  have h₂ := k i _ _ e
  calc
    _ = (f (g x) i - g x i) + (g x i - x i) := by abel
    _ = _ := by rw [h₁,h₂]; abel

theorem injective (h : Tri f) : Injective f := by
  intro x y he
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hi := h i x y (fun j hj => ih j hj)
    rw [he] at hi
    exact sub_right_injective hi

end Tri

theorem PMap.update {f : E → Vec n} {p : E → ℝ} (hf : PMap f) (i : Fin n)
    (hp : Poly p) : PMap (fun x => Function.update (f x) i (p x)) := by
  apply PMap.vec
  intro j
  by_cases h : j = i
  · subst j
    simpa using hp
  · simpa only [Function.update_of_ne h] using hf.coord j


theorem Tri.polynomial_inverse {f : Vec n → Vec n} (h : Tri f) (hf : PMap f) :
    ∃ g : Vec n → Vec n, PMap g ∧ LeftInverse g f ∧ RightInverse g f := by
  have aux (k : ℕ) (hk : k ≤ n) :
      ∃ g : Vec n → Vec n, PMap g ∧ ∀ y : Vec n, ∀ i : Fin n, i.val < k → f (g y) i = y i := by
    induction k with
    | zero => exact ⟨_,PMap.id,fun _ i hi => (Nat.not_lt_zero i.val hi).elim⟩
    | succ k ih =>
      obtain ⟨g,hg,he⟩ := ih (by omega)
      let i : Fin n := ⟨k,hk⟩
      let p (y : Vec n) := y i + g y i - f (g y) i
      have hp : Poly p := ((PMap.id.coord i).add (hg.coord i)).sub ((hf.comp hg).coord i)
      refine ⟨_,hg.update i hp,fun y j hj => ?_⟩
      let z := update (g y) i (p y)
      have hz : Before i z (g y) := fun l hl => update_of_ne hl.ne _ _
      have hji : j ≤ i := Nat.le_of_lt_succ hj
      have eq := h j z (g y) (fun l hl => hz l (hl.trans_le hji))
      rcases hji.eq_or_lt with heq|hlt
      · subst j
        change f z i = y i
        have hu : z i = p y := update_self _ _ _
        rw [hu] at eq
        unfold p at eq
        linear_combination eq
      · rw [hz j hlt] at eq
        exact (sub_left_injective eq).trans (he _ _ hlt)
  obtain ⟨g,hg,he⟩ := aux n le_rfl
  have hr : RightInverse g f := fun y => funext fun i => he _ _ i.isLt
  exact ⟨g,hg,fun x => h.injective (hr (f x)),hr⟩

end OneSided.MalcevRep
