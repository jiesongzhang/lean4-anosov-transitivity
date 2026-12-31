module

public import OneSided.MalcevRepReal

/-!
# Real powers for an associative triangular polynomial law

Solve the right-multiplication recurrence with the base as parameter.
The additive law in time and the law of iterated powers follow from
polynomial interpolation in one variable.
-/

@[expose] public section
noncomputable section
namespace OneSided.MalcevRep.RealLaw

variable {n : ℕ} (M : RealLaw n)

def powering : Solution (fun z : Vec n × Vec n => M.op (z.2,z.1))
    (fun _ => (0 : Vec n)) :=
  Classical.choice (solution (M.poly.comp (PMap.snd.pair PMap.fst))
    (PMap.const _) M.left)

def pow (x : Vec n) (t : ℝ) := M.powering.orbit (x,t)

theorem pow_poly {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → Vec n} {g : E → ℝ} (hf : PMap f) (hg : Poly g) :
    PMap (fun a => M.pow (f a) (g a)) := M.powering.poly.comp (hf.pair hg.pmap)

@[simp] theorem pow_zero (x : Vec n) : M.pow x 0 = 0 := M.powering.zero x

theorem pow_succ (x : Vec n) (t : ℝ) : M.pow x (t+1) = M.op (M.pow x t,x) :=
  M.powering.step x t

@[simp] theorem pow_one (x : Vec n) : M.pow x 1 = x := by
  simpa only [zero_add,M.pow_zero,M.zero_left] using M.pow_succ x 0

theorem pow_add (x : Vec n) (s t : ℝ) : M.pow x (s+t) = M.op (M.pow x s,M.pow x t) := by
  refine (M.pow_poly (PMap.const x) ((Poly.const s).add Poly.id)).eq_nat
    (M.poly.comp ((PMap.const (M.pow x s)).pair (M.pow_poly (PMap.const x) Poly.id))) ?_ t
  intro k
  induction k with
  | zero => simp only [Nat.cast_zero,add_zero,M.pow_zero,M.zero_right]
  | succ k ih =>
    rw [Nat.cast_succ,← add_assoc,M.pow_succ,M.pow_succ,ih,M.assoc]

theorem pow_pow (x : Vec n) (s t : ℝ) : M.pow (M.pow x s) t = M.pow x (t*s) := by
  refine (M.pow_poly (PMap.const (M.pow x s)) Poly.id).eq_nat
    (M.pow_poly (PMap.const x) (Poly.id.mul (Poly.const s))) ?_ t
  intro k
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ,M.pow_succ,ih,add_mul,one_mul,M.pow_add]

theorem pow_origin (t : ℝ) : M.pow 0 t = 0 := by
  simpa only [M.pow_zero,mul_zero] using M.pow_pow 0 0 t

theorem pow_neg (x : Vec n) : M.op (M.pow x (-1),x) = 0 := by
  rw [← M.pow_succ,neg_add_cancel,M.pow_zero]

theorem power_difference (i : Fin n) (x y : Vec n) (he : Before i x y) (t : ℝ) :
    M.pow x t i - M.pow y t i = t * (x i - y i) := by
  refine ((M.pow_poly (PMap.const x) Poly.id).coord i |>.sub
    ((M.pow_poly (PMap.const y) Poly.id).coord i)).eq_nat
    (Poly.id.mul (Poly.const _)) ?_ t
  have aux (k : ℕ) : Before i (M.pow x k) (M.pow y k) ∧
      M.pow x k i - M.pow y k i = (k:ℝ) * (x i-y i) := by
    induction k with
    | zero => simp only [Nat.cast_zero,M.pow_zero,sub_self,zero_mul]; exact ⟨fun _ _ => rfl,True.intro⟩
    | succ k ih =>
      rw [Nat.cast_succ,M.pow_succ,M.pow_succ]
      exact ⟨M.before ih.1 he,by rw [M.delta i ih.1 he,ih.2,add_mul,one_mul]⟩
  exact fun k => (aux k).2

end OneSided.MalcevRep.RealLaw
