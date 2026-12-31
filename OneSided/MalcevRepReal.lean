module

public import OneSided.MalcevRepCoordinates

/-!
# Extending the integral multiplication to real coordinates

Polynomial identities on the whole integer grid hold on the entire
real coordinate space. Extend associativity in one argument at a time.
Triangularity is expressed as a difference formula for the product.
-/

@[expose] public section
noncomputable section
namespace OneSided.MalcevRep
open Function

variable {n : ℕ}

/-- An associative triangular polynomial operation with identity zero. -/
structure RealLaw (n : ℕ) extends Law n where
  zero_left : ∀ x, op (0,x) = x
  zero_right : ∀ x, op (x,0) = x
  assoc : ∀ x y z, op (op (x,y),z) = op (x,op (y,z))

namespace Law

variable (M : Law n)

theorem delta (i : Fin n) {a b x y : Vec n} (hab : Before i a b) (hxy : Before i x y) :
    M.op (a,x) i - M.op (b,y) i = (a i-b i) + (x i-y i) := by
  have hl := M.left x i a b hab
  have hr := M.right b i x y hxy
  dsimp only at hl hr
  linear_combination hl + hr

theorem before {i : Fin n} {a b x y : Vec n} (hab : Before i a b) (hxy : Before i x y) :
    Before i (M.op (a,x)) (M.op (b,y)) := by
  intro j hj
  have d := M.delta j (a := a) (b := b) (x := x) (y := y)
    (fun k hk => hab _ (hk.trans hj)) (fun k hk => hxy _ (hk.trans hj))
  rw [hab _ hj,hxy _ hj,sub_self,sub_self,zero_add] at d
  exact sub_eq_zero.mp d

end Law

namespace Coordinates

variable {Γ : Type*} [Group Γ] (C : Coordinates (⊤ : Subgroup Γ))

theorem c_mul (x y : Γ) : C.c (x*y) = C.law.op (C.c x,C.c y) :=
  C.mul _ (Subgroup.mem_top _) _ (Subgroup.mem_top _)

theorem ext_grid {d : ℕ} {f g : Vec C.d → Vec d} (hf : PMap f) (hg : PMap g)
    (h : ∀ x : Γ, f (C.c x) = g (C.c x)) (x : Vec C.d) : f x = g x := by
  apply hf.grid hg _ x
  intro u hu
  obtain ⟨y,-,rfl⟩ := C.onto _ hu
  exact h y

def realLaw : RealLaw C.d where
  toLaw := C.law
  zero_left := C.ext_grid (C.law.poly.comp ((PMap.const 0).pair PMap.id)) PMap.id
    fun x => by rw [← C.one,← C.c_mul,one_mul]
  zero_right := C.ext_grid (C.law.poly.comp (PMap.id.pair (PMap.const 0))) PMap.id
    fun x => by rw [← C.one,← C.c_mul,mul_one]
  assoc := by
    intro x y z
    let M := C.law.op
    have hp := C.law.poly
    refine C.ext_grid (hp.comp ((hp.comp (PMap.id.pair (PMap.const y))).pair (PMap.const z)))
      (hp.comp (PMap.id.pair (PMap.const (M (y,z))))) (fun a => ?_) x
    refine C.ext_grid (hp.comp ((hp.comp ((PMap.const (C.c a)).pair PMap.id)).pair
      (PMap.const z))) (hp.comp ((PMap.const (C.c a)).pair
        (hp.comp (PMap.id.pair (PMap.const z))))) (fun b => ?_) y
    refine C.ext_grid (hp.comp ((PMap.const (M (C.c a,C.c b))).pair PMap.id))
      (hp.comp ((PMap.const (C.c a)).pair (hp.comp ((PMap.const (C.c b)).pair PMap.id))))
      (fun c => ?_) z
    simp only [M,← C.c_mul,mul_assoc]

end Coordinates
end OneSided.MalcevRep
