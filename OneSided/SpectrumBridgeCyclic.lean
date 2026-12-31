module

public import OneSided.SpectrumBridgeLinearGap
public import Mathlib.Data.ZMod.Basic

/-!
# Solving the linear error equation on arbitrary finite intervals

A period larger than the diameter of the prescribed finite set avoids
collisions of its indices. On that cycle the homogeneous equation has
only the zero solution, so finite-dimensional linear algebra solves every
inhomogeneous equation. The normalized gap gives a bound independent of
the chosen cycle.
-/

@[expose] public section

open Function Set Module
namespace OneSided.SpectrumBridge

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

noncomputable def cyclic (A : X ≃L[ℝ] X) (N : ℕ) : End ℝ (ZMod (N+1) → X) where
  toFun v := fun i => A (v i) - v (i+1)
  map_add' u v := by
    ext i
    simp only [Pi.add_apply,map_add]
    abel
  map_smul' r v := by
    ext i
    simp only [Pi.smul_apply,map_smul,RingHom.id_apply,smul_sub]

private theorem injective_mod (s : Finset ℤ) :
    ∃ N : ℕ, Set.InjOn (fun n : ℤ => (n : ZMod (N+1))) s := by
  let k := s.sup Int.natAbs
  refine ⟨2*k,fun x hx y hy he => ?_⟩
  have hx' : x.natAbs ≤ k := Finset.le_sup (f := Int.natAbs) hx
  have hy' : y.natAbs ≤ k := Finset.le_sup (f := Int.natAbs) hy
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub x y (2*k+1)).mp he
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
  omega

omit [NormedSpace ℝ X] in
theorem periodize (s : Finset ℤ) (u : ℤ → X) {R : ℝ} (h : ∀ n, ‖u n‖ ≤ R) :
    ∃ (N : ℕ) (w : ZMod (N+1) → X), (∀ i, ‖w i‖ ≤ R) ∧ ∀ n ∈ s, w n = u n := by
  classical
  obtain ⟨N,hN⟩ := injective_mod s
  let p (i : ZMod (N+1)) : Prop := ∃ n ∈ s, (n : ZMod (N+1)) = i
  let q (i : ZMod (N+1)) := if h : p i then h.choose else 0
  refine ⟨N,u ∘ q,fun i => h _,fun n hn => ?_⟩
  have hp : p n := ⟨n,hn,rfl⟩
  change u (q n) = _
  unfold q
  rw [dite_eq_left hp,hN hp.choose_spec.1 hn hp.choose_spec.2]

variable [FiniteDimensional ℝ X] (A : X ≃L[ℝ] X) (hA : LiftHyperbolic A.toLinearEquiv.toLinearMap)

include hA in
theorem cyclic_surjective (N : ℕ) : Surjective (cyclic A N) := by
  apply LinearMap.injective_iff_surjective.mp
  intro u v he
  let w (n : ℤ) := (u-v) (n : ZMod (N+1))
  have h₀ : cyclic A N (u-v) = 0 := by rw [map_sub,he,sub_self]
  have hw (n) : A (w n) = w (n+1) := by
    unfold w
    rw [Int.cast_add,Int.cast_one]
    exact sub_eq_zero.mp (congrFun h₀ (n : ZMod (N+1)))
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun i => ‖(u-v) i‖) Finset.univ_nonempty
  apply sub_eq_zero.mp
  funext j
  obtain ⟨m,rfl⟩ := ZMod.intCast_surjective j
  have hz := hyperbolic_bounded_zero A hA (u := fun n => w (m+n))
    (fun n => by rw [hw,add_assoc]) ⟨_,fun n => hi _ (Finset.mem_univ _)⟩
  rw [add_zero] at hz
  exact hz

include hA in
theorem finite_solution {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℤ → X, (∀ n, ‖u n‖ ≤ R) → ∀ s : Finset ℤ,
      ∃ w : ℤ → X, (∀ n, ‖w n‖ ≤ C) ∧ ∀ n ∈ s, A (w n) - w (n+1) = u n := by
  obtain ⟨C,hC,hbound⟩ := linear_apriori A hA hR
  refine ⟨C,hC,fun u hu s => ?_⟩
  obtain ⟨N,b,hb,he⟩ := periodize s u hu
  obtain ⟨v,hv⟩ := cyclic_surjective A hA N b
  let w (n : ℤ) := v (n : ZMod (N+1))
  have hw (n) : A (w n) - w (n+1) = b n := by
    unfold w
    rw [Int.cast_add,Int.cast_one]
    exact congrFun hv _
  refine ⟨w,hbound w ?_ (fun n => by rw [hw]; exact hb _),
    fun n hn => (hw n).trans (he n hn)⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v i‖) Finset.univ_nonempty
  obtain ⟨m,rfl⟩ := ZMod.intCast_surjective i
  exact ⟨m,fun _ => hi _ (Finset.mem_univ _)⟩

end OneSided.SpectrumBridge
