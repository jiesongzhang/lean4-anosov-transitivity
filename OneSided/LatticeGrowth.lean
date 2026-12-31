module

public import OneSided.WordGrowth
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

/-!
# The exact growth degree of a virtually free abelian group

This calculation is downstream of the classification. The exponent
in the coarse dynamical bound is used to reach Gromov's theorem. Once
the torus model is known, direct counting gives the optimal exponent.
-/

@[expose] public section
noncomputable section
open Function Set
open scoped Pointwise
namespace OneSided.LatticeGrowth

variable {G : Type*} [Group G] {d : ℕ}
  {N : Subgroup G} [N.Normal] (e : N ≃* Multiplicative (Fin d → ℤ))

private def rep (N : Subgroup G) [N.Normal] (q : G ⧸ N) : G := Quotient.out q

private theorem rep_eq (q : G ⧸ N) : QuotientGroup.mk' N (rep N q) = q :=
  Quotient.out_eq' q

private def part (N : Subgroup G) [N.Normal] (x : G) : N :=
  ⟨x * (rep N (QuotientGroup.mk' N x))⁻¹, (QuotientGroup.eq_one_iff _).mp (by
    change QuotientGroup.mk' N _ = 1
    rw [map_mul, map_inv, rep_eq, mul_inv_cancel])⟩

private theorem part_mul (x y : G) :
    part N (x*y) = part N x * part N (rep N (QuotientGroup.mk' N x) * y) := by
  apply Subtype.ext
  simp only [part,Subgroup.coe_mul,map_mul,rep_eq]
  group

private def coord (x : G) (i : Fin d) : ℤ := (e (part N x)).toAdd i

private theorem coord_mul (x y : G) (i : Fin d) :
    coord e (x*y) i = coord e x i + coord e (rep N (QuotientGroup.mk' N x) * y) i := by
  unfold coord
  rw [part_mul,map_mul]
  rfl

private theorem separate {x y : G}
    (hq : QuotientGroup.mk' N x = QuotientGroup.mk' N y)
    (he : ∀ i, coord e x i = coord e y i) : x = y := by
  have hp : part N x = part N y :=
    e.injective (Multiplicative.toAdd.injective (funext he))
  have h := congrArg Subtype.val hp
  simp only [part,hq] at h
  exact mul_right_cancel h

variable [N.FiniteIndex]

private theorem linear_bound {S : Set G} (hs : S.Finite) :
    ∃ k : ℕ, ∀ (n : ℕ) (x : G), x ∈ wordBall S n → ∀ i,
      (coord e x i).natAbs ≤ (n+1) * k := by
  let letters := insert 1 (S ∪ S⁻¹)
  let steps := insert 1 (Set.range (rep N) * letters)
  have hsteps : steps.Finite :=
    ((Set.finite_range _).mul ((hs.union hs.inv).insert 1)).insert 1
  obtain ⟨k,hk⟩ := ((hsteps.prod (Set.finite_univ (α := Fin d))).image
    fun p ↦ (coord e p.1 p.2).natAbs).bddAbove
  have hstep (x : G) (hx : x ∈ steps) (i : Fin d) : (coord e x i).natAbs ≤ k :=
    hk ⟨(x,i),⟨hx,Set.mem_univ _⟩,rfl⟩
  refine ⟨k, ?_⟩
  intro n
  induction n with
  | zero =>
    intro x hx i
    simp only [wordBall,pow_zero,Set.mem_one] at hx
    subst x
    simpa using hstep 1 (Set.mem_insert _ _) i
  | succ n ih =>
    intro x hx i
    rw [wordBall,pow_succ,Set.mem_mul] at hx
    obtain ⟨a,ha,b,hb,rfl⟩ := hx
    rw [coord_mul, Nat.succ_mul]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (ih a ha i)
      (hstep _ (Set.mem_insert_of_mem _ (Set.mul_mem_mul (Set.mem_range_self _) hb)) i))

private def digit {m : ℕ} (z : ℤ) (h : z.natAbs ≤ m) : Fin (2*m+1) :=
  ⟨(z + m).toNat, by omega⟩

private theorem digit_inj {m : ℕ} {a b : ℤ} {ha : a.natAbs ≤ m} {hb : b.natAbs ≤ m}
    (h : digit a ha = digit b hb) : a = b := by
  have h' := congrArg Fin.val h
  simp only [digit] at h'
  omega

include e in
theorem upper [Group.FG G] : PolynomialGrowth G d := by
  classical
  let _ := Fintype.ofFinite (G ⧸ N)
  refine ⟨inferInstance,fun S hS ↦ ?_⟩
  obtain ⟨k,hk⟩ := linear_bound e hS
  refine ⟨(Fintype.card (G ⧸ N) : ℝ) * (2 * k + 1)^d, by positivity, fun n ↦ ?_⟩
  let c : wordBall S n → (G ⧸ N) × (Fin d → Fin (2*((n+1)*k)+1)) :=
    fun x ↦ (QuotientGroup.mk' N x.val,fun i ↦ digit _ (hk n x.val x.property i))
  have hc : Injective c := by
    intro x y h
    exact Subtype.ext (separate e (congrArg Prod.fst h)
      (fun i ↦ digit_inj (ha := hk n _ x.property i) (hb := hk n _ y.property i)
          (congrFun (congrArg Prod.snd h) i)))
  refine ⟨Finite.of_injective c hc, ?_⟩
  have hnum : (wordBall S n).ncard ≤ Fintype.card (G ⧸ N) * (2*((n+1)*k)+1)^d := by
    have h := Nat.card_le_card_of_injective c hc
    rw [Nat.card_coe_set_eq,Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_fun,
      Fintype.card_fin,Fintype.card_fin] at h
    exact h
  have hnum' : ((wordBall S n).ncard : ℝ) ≤
      (Fintype.card (G ⧸ N) : ℝ) * (2 * (((n : ℝ) + 1) * k) + 1)^d := by
    exact_mod_cast hnum
  refine hnum'.trans ?_
  rw [mul_assoc, ← mul_pow]
  gcongr
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

section Cube

omit [N.Normal] [N.FiniteIndex]
private def grid (u : Fin d → ℕ) : G :=
  (e.symm (Multiplicative.ofAdd (fun i ↦ (u i : ℤ)))).val

private theorem grid_zero : grid e 0 = 1 := by
  have hz : Multiplicative.ofAdd (fun i : Fin d ↦ (((0 : Fin d → ℕ) i) : ℤ)) = 1 := by
    apply Multiplicative.toAdd.injective
    funext i
    exact Nat.cast_zero
  rw [grid,hz,map_one,Subgroup.coe_one]

private theorem grid_add (u v : Fin d → ℕ) :
    grid e (u+v) = grid e u * grid e v := by
  have ha : Multiplicative.ofAdd (fun i ↦ ((u+v) i : ℤ)) =
      Multiplicative.ofAdd (fun i ↦ (u i : ℤ)) * Multiplicative.ofAdd (fun i ↦ (v i : ℤ)) := by
    apply Multiplicative.toAdd.injective
    funext i
    exact Nat.cast_add _ _
  rw [grid,ha,map_mul,Subgroup.coe_mul]
  rfl

private theorem grid_injective : Injective (grid e) := by
  intro x y h
  have he := e.symm.injective (Subtype.ext h)
  have hv := congrArg Multiplicative.toAdd he
  funext i
  apply Nat.cast_injective (R := ℤ)
  exact congrFun hv i

private def corners : Set G := Set.range (fun b : Fin d → Fin 2 ↦ grid e (fun i ↦ (b i).val))

private theorem grid_mem (n : ℕ) (u : Fin d → ℕ) (hu : ∀ i, u i ≤ n) :
    grid e u ∈ wordBall (corners e) n := by
  induction n generalizing u with
  | zero =>
    have h : u = 0 := funext fun i ↦ Nat.eq_zero_of_le_zero (hu i)
    rw [h,grid_zero,wordBall,pow_zero]
    exact Set.mem_one.mpr rfl
  | succ n ih =>
    let v (i : Fin d) := min n (u i)
    let b : Fin d → Fin 2 := fun i ↦ ⟨u i - v i, by have := hu i; unfold v; omega⟩
    have hb : u = v + fun i ↦ (b i).val := by
      funext i
      change u i = min n (u i) + (u i - min n (u i))
      omega
    rw [hb, grid_add, wordBall, pow_succ]
    exact Set.mul_mem_mul (ih _ fun i ↦ min_le_left _ _)
      (Set.mem_insert_of_mem _ (Or.inl (show grid e _ ∈ corners e from ⟨b,rfl⟩)))

include e in
/-- A single finite alphabet produces at least the entire positive cube of side n+1. -/
theorem lower : ∃ S : Set G, S.Finite ∧ ∀ n : ℕ, (wordBall S n).Finite →
    (n+1)^d ≤ (wordBall S n).ncard := by
  classical
  refine ⟨corners e,Set.finite_range _,fun n hn ↦ ?_⟩
  let f : (Fin d → Fin (n+1)) → wordBall (corners e) n :=
    fun u ↦ ⟨grid e (fun i ↦ (u i).val), grid_mem e n _ (fun i ↦ Nat.le_of_lt_succ (u i).isLt)⟩
  have hf : Injective f := by
    intro u v h
    have he : grid e (fun i ↦ (u i).val) = grid e (fun i ↦ (v i).val) :=
      congrArg (fun t : wordBall (corners e) n ↦ t.val) h
    have hv := grid_injective e he
    exact funext fun i ↦ Fin.ext (congrFun hv i)
  have : Finite (wordBall (corners e) n) := hn
  have := Nat.card_le_card_of_injective f hf
  rw [Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin] at this
  exact this

include e in
theorem degree_le {k : ℕ} (h : PolynomialGrowth G k) : d ≤ k := by
  obtain ⟨S,hS,hb⟩ := lower e
  obtain ⟨C,hC,hup⟩ := h.2 S hS
  obtain ⟨n,hn⟩ := exists_nat_gt C
  obtain ⟨hf,hu⟩ := hup n
  have hl : (1 + (n : ℝ))^d ≤ ((wordBall S n).ncard : ℝ) := by
    rw [add_comm]
    exact_mod_cast hb n hf
  by_contra! hkd
  have hpow := pow_le_pow_right₀ (show 1 ≤ 1 + (n : ℝ) by simp) hkd
  rw [pow_succ'] at hpow
  exact (not_lt_of_ge (hpow.trans (hl.trans hu)))
    (mul_lt_mul_of_pos_right (by linarith) (by positivity))

end Cube

include e in
theorem polynomial_iff [Group.FG G] (k : ℕ) : PolynomialGrowth G k ↔ d ≤ k := by
  refine ⟨degree_le e,fun hk ↦ ⟨inferInstance,fun S hS ↦ ?_⟩⟩
  obtain ⟨C,hC,hb⟩ := (upper e).2 S hS
  refine ⟨C,hC,fun n ↦ ⟨(hb n).1,(hb n).2.trans ?_⟩⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by simp) hk) hC.le

end OneSided.LatticeGrowth
