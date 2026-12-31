module

public import OneSided.MalcevRepRecurrence

/-!
# Interpolating one triangular update at all integral times
-/

@[expose] public section
noncomputable section
namespace OneSided.MalcevRep
open Function

variable {n : ℕ} {T : Vec n → Vec n}

structure Flow (T : Vec n → Vec n) where
  atTime : Vec n × ℝ → Vec n
  poly : PMap atTime
  zero : ∀ x, atTime (x,0) = x
  step : ∀ x t, atTime (x,t+1) = T (atTime (x,t))
  tri : ∀ t, Tri (fun x => atTime (x,t))
  inj : Injective T

theorem Tri.flow (h : Tri T) (hp : PMap T) : Nonempty (Flow T) := by
  obtain ⟨A⟩ := solution (hp.comp (PMap.snd (E := Vec n))) PMap.id (fun _ => h)
  have hn (k : ℕ) : Tri (fun x => A.orbit (x,(k:ℝ))) := by
    induction k with
    | zero =>
      intro i x y _
      simp only [Nat.cast_zero,A.zero,sub_self]
    | succ k ih =>
      simp only [Nat.cast_succ,A.step]
      exact h.comp ih
  refine ⟨A.orbit,A.poly,A.zero,A.step,?_,h.injective⟩
  intro t i x y hxy
  have poly (a : Vec n) : Poly (fun s => A.orbit (a,s) i - a i) :=
    ((A.poly.comp ((PMap.const a).pair PMap.id)).coord i).sub (Poly.const _)
  exact (poly x).eq_nat (poly y) (fun k => hn k i x y hxy) t

theorem Flow.integer (A : Flow T) {x : Vec n} (u : ℤ → Vec n) (hu : u 0 = x)
    (hs : ∀ m, u (m+1) = T (u m)) (k : ℤ) : A.atTime (x,(k:ℝ)) = u k := by
  induction k using Int.induction_on with
  | zero => rw [Int.cast_zero,A.zero,hu]
  | succ n ih => rw [Int.cast_add,Int.cast_one,A.step,ih,hs]
  | pred n ih =>
    apply A.inj
    rw [← A.step,← hs,sub_add_cancel,Int.cast_sub,Int.cast_one,sub_add_cancel,ih]

end OneSided.MalcevRep
