module

public import OneSided.MalcevRepPoly
public import Mathlib.Topology.Instances.Int

/-!
# Integer grids and restriction of polynomial identities
-/

@[expose] public section
noncomputable section
namespace OneSided.MalcevRep
open Function Set

variable {n d : ℕ}

def Integral (x : Vec n) : Prop := ∀ i, ∃ z : ℤ, x i = (z : ℝ)

theorem integral_zero : Integral (0 : Vec n) := fun _ => ⟨0,Int.cast_zero.symm⟩

theorem Poly.grid {p q : Vec n → ℝ} (hp : Poly p) (hq : Poly q)
    (h : ∀ x, Integral x → p x = q x) (x : Vec n) : p x = q x := by
  have aux (k : ℕ) (y : Vec n) (hy : ∀ i : Fin n, k ≤ i.val → ∃ z : ℤ, y i = z) :
      p y = q y := by
    induction k generalizing y with
    | zero => exact h y fun i => hy i (Nat.zero_le _)
    | succ k ih =>
      by_cases hk : k < n
      · let j : Fin n := ⟨k,hk⟩
        let F (t : ℝ) := update y j t
        have hF : PMap F := by
          apply PMap.vec
          intro i
          by_cases he : i = j
          · subst i
            simpa [F] using Poly.id
          · simpa only [F,update_of_ne he] using Poly.const (E := ℝ) (y i)
        have he (m : ℕ) : p (F m) = q (F m) := by
          apply ih
          intro i hi
          by_cases hij : i = j
          · exact ⟨m, by simp [F,hij]⟩
          · have hne : i.val ≠ k := fun h' => hij (Fin.ext h')
            simpa only [F,update_of_ne hij] using hy i (by omega)
        simpa only [F,update_eq_self] using (hp.comp hF).eq_nat (hq.comp hF) he (y j)
      · exact ih y fun i hi => (hk (hi.trans_lt i.isLt)).elim
  exact aux n x fun i hi => (i.isLt.not_ge hi).elim

theorem PMap.grid {f g : Vec n → Vec d} (hf : PMap f) (hg : PMap g)
    (h : ∀ x, Integral x → f x = g x) (x : Vec n) : f x = g x :=
  funext fun i => (hf.coord i).grid (hg.coord i) (fun y hy => congrFun (h y hy) i) x

theorem discrete_grid (n : ℕ) : IsDiscrete {x : Vec n | Integral x} := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  intro x hx
  refine ⟨Metric.ball x 1, Metric.isOpen_ball,?_⟩
  ext y
  constructor
  · rintro ⟨hy,hy'⟩
    apply Set.mem_singleton_iff.mpr
    funext i
    obtain ⟨z,hz⟩ := hx i
    obtain ⟨w,hw⟩ := hy' i
    have h : dist (y i) (x i) < 1 :=
      lt_of_le_of_lt (dist_le_pi_dist _ _ i) (Metric.mem_ball.mp hy)
    rw [hz,hw,Real.dist_eq,← Int.cast_sub,← Int.cast_abs] at h
    have he : |w-z| < 1 := by exact_mod_cast h
    rw [abs_lt] at he
    rw [hw,hz,show w = z from by omega]
  · rintro rfl
    exact ⟨Metric.mem_ball_self zero_lt_one,hx⟩

end OneSided.MalcevRep
