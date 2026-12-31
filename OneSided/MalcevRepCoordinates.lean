module

public import OneSided.MalcevRepBlock
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.Tactic.Group

/-!
# Integral triangular coordinates on a normal subgroup

A coordinate system represents the subgroup exactly on an integer
grid. Both multiplication and every ambient conjugation are restrictions
of triangular polynomial formulas. This stronger induction statement
provides the action needed at the next cyclic extension.
-/

@[expose] public section
noncomputable section
namespace OneSided.MalcevRep
open Function Set Subgroup commutatorElement

variable {Γ : Type*} [Group Γ]

structure Coordinates (H : Subgroup Γ) where
  d : ℕ
  c : Γ → Vec d
  inj : InjOn c (H : Set Γ)
  int : ∀ y ∈ H, Integral (c y)
  onto : ∀ u, Integral u → ∃ y ∈ H, c y = u
  one : c 1 = 0
  law : Law d
  mul : ∀ y ∈ H, ∀ z ∈ H, c (y*z) = law.op (c y,c z)
  act : Γ → Auto d
  conj : ∀ g, ∀ y ∈ H, c (g*y*g⁻¹) = (act g).map (c y)

namespace Coordinates

def bot (Γ : Type*) [Group Γ] : Coordinates (⊥ : Subgroup Γ) where
  d := 0
  c _ := 0
  inj := by
    intro x hx y hy _
    exact (Subgroup.mem_bot.mp hx).trans (Subgroup.mem_bot.mp hy).symm
  int _ _ := integral_zero
  onto _ _ := ⟨1,Subgroup.one_mem _,Subsingleton.elim _ _⟩
  one := rfl
  law := ⟨_,PMap.const 0,fun _ i => Fin.elim0 i,fun _ i => Fin.elim0 i⟩
  mul _ _ _ _ := rfl
  act _ := ⟨_,PMap.id,fun i => Fin.elim0 i⟩
  conj _ _ _ := rfl

variable {H : Subgroup Γ} (C : Coordinates H) (x g : Γ)
  (hi : ∀ k : ℤ, x^k ∈ H → k = 0)

open Classical in
def index (H : Subgroup Γ) (x y : Γ) : ℤ :=
  if h : ∃ k : ℤ, y*(x^k)⁻¹ ∈ H then Classical.choose h else 0

def addCoord (y : Γ) : Vec (C.d+1) :=
  pack (index H x y) (C.c (y*(x ^ index H x y)⁻¹))

include hi in
theorem index_mul {u : Γ} (hu : u ∈ H) (m : ℤ) : index H x (u*x^m) = m := by
  have h : ∃ k : ℤ, u*x^m*(x^k)⁻¹ ∈ H := ⟨m,by simpa using hu⟩
  rw [index, dite_eq_left h]
  have ha := H.mul_mem (H.inv_mem hu) (Classical.choose_spec h)
  rw [← mul_assoc,inv_mul_cancel_left,← zpow_sub] at ha
  exact (sub_eq_zero.mp (hi _ ha)).symm

include hi in
theorem addCoord_mul {u : Γ} (hu : u ∈ H) (m : ℤ) :
    C.addCoord x (u*x^m) = pack m (C.c u) := by
  rw [addCoord,index_mul x hi hu,mul_inv_cancel_right]

variable [H.Normal]

theorem action_power {u : Γ} (hu : u ∈ H) (m : ℤ) :
    (C.act x).flow.atTime (C.c u,m) = C.c (x^m*u*(x^m)⁻¹) := by
  refine (C.act x).flow.integer (fun k => C.c (x^k*u*(x^k)⁻¹))
    (by simp) (fun k => ?_) m
  rw [← C.conj x _ (Subgroup.Normal.conj_mem _ hu _),add_comm,zpow_add,zpow_one]
  congr 1
  group

def defect (g x : Γ) (m : ℤ) := g*x^m*g⁻¹*(x^m)⁻¹

variable (hc : ∀ g : Γ, g*x*g⁻¹*x⁻¹ ∈ H)

include hc in
theorem defect_mem (m : ℤ) : defect g x m ∈ H := by
  let q := QuotientGroup.mk' H
  have hx : Commute (q g) (q x) := by
    rw [← commutatorElement_eq_one_iff_commute,← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (hc g)
  apply (QuotientGroup.eq_one_iff _).mp
  change q ⁅g,x^m⁆ = 1
  rw [map_commutatorElement,map_zpow,commutatorElement_eq_one_iff_commute]
  exact hx.zpow_right _

include hc in
theorem defect_power (m : ℤ) :
    (C.law.shift (C.act x) (C.c (defect g x 1))).flow.atTime (0,m) =
      C.c (defect g x m) := by
  refine (C.law.shift (C.act x) _).flow.integer (fun k => C.c (defect g x k))
    (by simp [defect,C.one]) (fun k => ?_) m
  change C.c (defect g x (k+1)) = C.law.op
    (C.c (defect g x 1), (C.act x).map (C.c (defect g x k)))
  have hk := defect_mem x g hc k
  rw [← C.conj x _ hk,← C.mul _ (defect_mem x g hc 1) _
    (Subgroup.Normal.conj_mem _ hk _)]
  congr 1
  unfold defect
  rw [add_comm k,zpow_add,zpow_one]
  group

end Coordinates
end OneSided.MalcevRep
