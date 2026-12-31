module

public import OneSided.MalcevRepOrbit
public import OneSided.MalcevRepGrid

/-!
# Extending triangular maps by a cyclic coordinate

The new coordinate is placed first. Right multiplication by a fixed
group element may change the old coordinates through this new one.
-/

@[expose] public section
noncomputable section
namespace OneSided.MalcevRep
open Function

variable {n : ℕ}

def head (x : Vec (n+1)) := x 0
def tail (x : Vec (n+1)) : Vec n := fun i => x i.succ
def pack (a : ℝ) (v : Vec n) : Vec (n+1) := Fin.cons a v

@[simp] theorem head_pack (a : ℝ) (v : Vec n) : head (pack a v) = a := rfl
@[simp] theorem tail_pack (a : ℝ) (v : Vec n) : tail (pack a v) = v := by
  funext i
  simp [tail,pack]

@[simp] theorem pack_head_tail (x : Vec (n+1)) : pack (head x) (tail x) = x := by
  funext i
  cases i using Fin.cases <;> simp [pack,head,tail]

@[simp] theorem pack_zero : pack 0 (0 : Vec n) = 0 := pack_head_tail (0 : Vec (n+1))

theorem Integral.tail {x : Vec (n+1)} (h : Integral x) : Integral (tail x) :=
  fun i => h i.succ

theorem Integral.pack {x : Vec n} (h : Integral x) (k : ℤ) :
    Integral (MalcevRep.pack k x) := by
  intro i
  cases i using Fin.cases with
  | zero => exact ⟨k,rfl⟩
  | succ i => simpa only [MalcevRep.pack,Fin.cons_succ] using h i

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem PMap.tail {f : E → Vec (n+1)} (hf : PMap f) :
    PMap (fun x => MalcevRep.tail (f x)) := PMap.vec fun i => hf.coord i.succ

theorem PMap.head {f : E → Vec (n+1)} (hf : PMap f) :
    Poly (fun x => MalcevRep.head (f x)) := hf.coord 0

theorem PMap.pack {f : E → ℝ} {g : E → Vec n} (hf : Poly f) (hg : PMap g) :
    PMap (fun x => MalcevRep.pack (f x) (g x)) := by
  apply PMap.vec
  intro i
  cases i using Fin.cases with
  | zero => exact hf
  | succ i => simpa only [MalcevRep.pack,Fin.cons_succ] using hg.coord i

theorem tri_block (f : Vec (n+1) → Vec (n+1)) (a : ℝ)
    (hh : ∀ x, head (f x) = head x + a)
    (ht : ∀ t, Tri (fun y => tail (f (pack t y)))) : Tri f := by
  intro i x y h
  cases i using Fin.cases with
  | zero =>
    change head (f x) - head x = head (f y) - head y
    rw [hh,hh]
    abel
  | succ i =>
    have h₀ : head x = head y := h 0 (Fin.succ_pos _)
    have ht' : Before i (tail x) (tail y) := fun j hj => h _ (Fin.succ_lt_succ_iff.mpr hj)
    have he := ht (head x) i _ _ ht'
    dsimp only at he
    rw [pack_head_tail,h₀,pack_head_tail] at he
    exact he

structure Auto (n : ℕ) where
  map : Vec n → Vec n
  poly : PMap map
  tri : Tri map

def Auto.flow (A : Auto n) : Flow A.map :=
  Classical.choice (A.tri.flow A.poly)

structure Law (n : ℕ) where
  op : Vec n × Vec n → Vec n
  poly : PMap op
  left : ∀ y, Tri (fun x => op (x,y))
  right : ∀ x, Tri (fun y => op (x,y))

namespace Law

variable (M : Law n) (A B : Auto n)

def extend : Law (n+1) where
  op z := pack (head z.1 + head z.2) (M.op (tail z.1,A.flow.atTime (tail z.2,head z.1)))
  poly := PMap.pack (PMap.fst.head.add PMap.snd.head) (M.poly.comp
    (PMap.fst.tail.pair (A.flow.poly.comp (PMap.snd.tail.pair PMap.fst.head.pmap))))
  left := by
    intro y
    apply tri_block _ (head y) (fun _ => rfl)
    intro t
    simp only [tail_pack,head_pack]
    exact M.left _
  right := by
    intro x
    apply tri_block _ (head x) (fun _ => add_comm _ _)
    intro t
    simp only [tail_pack,head_pack]
    exact (M.right _).comp (A.flow.tri _)

def shift (u : Vec n) : Auto n where
  map z := M.op (u,A.map z)
  poly := M.poly.comp ((PMap.const u).pair A.poly)
  tri := (M.right u).comp A.tri

def outer (u : Vec n) : Auto (n+1) where
  map x := pack (head x)
    (M.op (B.map (tail x), (M.shift A u).flow.atTime (0,head x)))
  poly := PMap.pack PMap.id.head (M.poly.comp ((B.poly.comp PMap.id.tail).pair
    ((M.shift A u).flow.poly.comp ((PMap.const 0).pair PMap.id.head.pmap))))
  tri := by
    refine tri_block _ 0 ?_ ?_
    · exact fun x => (add_zero (head x)).symm
    intro t
    simp only [tail_pack,head_pack]
    exact (M.left _).comp B.tri

end Law
end OneSided.MalcevRep
