module

public import OneSided.MalcevRepPowers
public import Mathlib.Topology.Algebra.Group.Basic

/-!
# The real group defined by a triangular polynomial operation

The coordinate flag bounds the nilpotency class by the number of
coordinates. Taking a commutator kills at least one more coordinate.
-/

@[expose] public section
noncomputable section
namespace OneSided.MalcevRep
open Function Set Subgroup Topology commutatorElement

variable {n : ℕ} (M : RealLaw n)

/-- Keep the triangular multiplication separate from pointwise multiplication. -/
@[ext] structure Point (M : RealLaw n) where
  val : Vec n

namespace Point

instance : Group (Point M) where
  mul x y := ⟨M.op (x.val,y.val)⟩
  one := ⟨0⟩
  inv x := ⟨M.pow x.val (-1)⟩
  mul_assoc x y z := Point.ext (M.assoc _ _ _)
  one_mul x := Point.ext (M.zero_left _)
  mul_one x := Point.ext (M.zero_right _)
  inv_mul_cancel x := Point.ext (M.pow_neg _)

variable {M}

@[simp] theorem val_one : (1 : Point M).val = 0 := rfl
@[simp] theorem val_mul (x y : Point M) : (x*y).val = M.op (x.val,y.val) := rfl
@[simp] theorem val_inv (x : Point M) : (x⁻¹).val = M.pow x.val (-1) := rfl

instance : TopologicalSpace (Point M) :=
  TopologicalSpace.induced Point.val inferInstance

variable (M)

def coords : Point M ≃ₜ Vec n :=
  let e : Point M ≃ Vec n := ⟨Point.val,Point.mk,fun _ => rfl,fun _ => rfl⟩
  e.toHomeomorphOfIsInducing (IsInducing.induced Point.val)

instance : IsTopologicalGroup (Point M) where
  continuous_mul := by
    rw [(coords M).isInducing.continuous_iff]
    exact M.poly.smooth.continuous.comp
      (((coords M).continuous.comp continuous_fst).prodMk
        ((coords M).continuous.comp continuous_snd))
  continuous_inv := by
    rw [(coords M).isInducing.continuous_iff]
    exact (M.pow_poly PMap.id (Poly.const (-1))).smooth.continuous.comp (coords M).continuous

variable {M}

theorem commutator_zero (x y : Point M) (i : Fin n) (hz : Before i x.val 0) :
    (⁅x,y⁆ : Point M).val i = 0 := by
  have hl (j : Fin n) (hj : j ≤ i) : (x*y).val j = (y*x).val j := by
    have hz' : Before j x.val 0 := fun k hk => hz _ (hk.trans_le hj)
    have a := M.left y.val j x.val 0 hz'
    have b := M.right y.val j x.val 0 hz'
    dsimp only at a b
    rw [M.zero_left] at a
    rw [M.zero_right] at b
    exact sub_left_injective (a.trans b.symm)
  have ha := M.left ((y*x)⁻¹).val i (x*y).val (y*x).val (fun j hj => hl j hj.le)
  rw [hl i le_rfl] at ha
  have he : ((x*y) * (y*x)⁻¹).val i = ((y*x) * (y*x)⁻¹).val i :=
    sub_left_injective ha
  rw [mul_inv_cancel,mul_inv_rev] at he
  rw [commutatorElement_def,mul_assoc (x*y)]
  exact he

theorem central (k : ℕ) (x : Point M)
    (hz : ∀ j : Fin n, j.val + k < n → x.val j = 0) :
    x ∈ upperCentralSeries (Point M) k := by
  induction k generalizing x with
  | zero =>
    apply Subgroup.mem_bot.mpr
    exact Point.ext (funext fun i => hz i (by omega))
  | succ k ih =>
    apply mem_upperCentralSeries_succ_iff.mpr
    intro y
    apply ih
    intro i hi
    exact commutator_zero x y i fun j hj => hz j (by omega)

instance : Group.IsNilpotent (Point M) :=
  ⟨n,top_unique (fun x _ => central n x fun j h => by omega)⟩

end Point
end OneSided.MalcevRep
