module

public import OneSided.MalcevRepTriangular

/-!
# Polynomial interpolation of discrete trajectories

The recurrence also determines negative integer times, since each
triangular update is injective.
-/

@[expose] public section
noncomputable section
namespace OneSided.MalcevRep
open Function

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Solution (S : E × Vec n → Vec n) (B : E → Vec n) where
  orbit : E × ℝ → Vec n
  poly : PMap orbit
  zero : ∀ e, orbit (e,0) = B e
  step : ∀ e t, orbit (e,t+1) = S (e,orbit (e,t))

theorem solution {S : E × Vec n → Vec n} {B : E → Vec n}
    (hs : PMap S) (hb : PMap B) (ht : ∀ e, Tri (fun z => S (e,z))) :
    Nonempty (Solution S B) := by
  have aux (k : ℕ) (hk : k ≤ n) :
      ∃ p : E × ℝ → Vec n, PMap p ∧ (∀ e, p (e,0) = B e) ∧
      ∀ e t, ∀ i : Fin n, i.val < k → p (e,t+1) i = S (e,p (e,t)) i := by
    induction k with
    | zero =>
      exact ⟨_,hb.comp PMap.fst,fun _ => rfl,fun _ _ i hi => (Nat.not_lt_zero i.val hi).elim⟩
    | succ k ih =>
      obtain ⟨p,hp,hz,he⟩ := ih (by omega)
      let i : Fin n := ⟨k,hk⟩
      have h := ((hs.comp (PMap.fst.pair hp)).coord i).sub (hp.coord i)
      obtain ⟨A,hA,hAz,hAe⟩ := h.discrete_primitive
      let b (z : E × ℝ) := B z.1 i + A z
      let q (z : E × ℝ) := update (p z) i (b z)
      have hq : PMap q := hp.update i (((hb.comp PMap.fst).coord i).add hA)
      refine ⟨q,hq,fun e => ?_,fun e t j hj => ?_⟩
      · simp [q,b,hAz,hz]
      have hlt (z : E × ℝ) : Before i (q z) (p z) := fun l hl => update_of_ne hl.ne _ _
      have hji : j ≤ i := Nat.le_of_lt_succ hj
      have hS := ht e j (q (e,t)) (p (e,t))
        (fun l hl => hlt _ l (hl.trans_le hji))
      rcases hji.eq_or_lt with hij|hlt'
      · subst j
        have hu (z) : q z i = b z := update_self _ _ _
        rw [hu] at hS ⊢
        dsimp only [b] at hS ⊢
        specialize hAe e t
        dsimp only at hAe
        linear_combination hAe - hS
      · rw [hlt _ j hlt'] at hS ⊢
        exact (he e t j hlt').trans (sub_left_injective hS).symm
  obtain ⟨p,hp,hz,he⟩ := aux n le_rfl
  exact ⟨p,hp,hz,fun e t => funext fun i => he e t i i.isLt⟩

end OneSided.MalcevRep
