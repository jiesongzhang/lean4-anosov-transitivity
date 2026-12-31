module

public import OneSided.JordanMixing
import Mathlib.Tactic.FinCases

/-!
# Classification of the example in standard coordinates

The change of coordinates merely lists the two pairs consecutively.
The finite quotient in the theorem can be taken to be trivial, and
the stable modulus is the prescribed eigenvalue of the original matrix.
This construction uses no classification theorem.
-/

@[expose] public section
noncomputable section
namespace OneSided.Jordan
open Function

def flatten : Space ≃L[ℝ] RealCoords 4 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => ![z.fst 0,z.fst 1,z.snd 0,z.snd 1]
      invFun := fun z => pair (vec (z 0) (z 1)) (vec (z 2) (z 3))
      map_add' := by intro x y; funext i; fin_cases i <;> rfl
      map_smul' := by intro a x; funext i; fin_cases i <;> rfl
      left_inv := by intro x; apply space_ext <;> apply plane_ext <;> rfl
      right_inv := by intro y; funext i; fin_cases i <;> rfl }

theorem flatten_grid (z : Space) : IntegerPoint (flatten z) ↔ grid z := by
  constructor
  · intro h
    constructor <;> intro i <;> fin_cases i
    · exact h 0
    · exact h 1
    · exact h 2
    · exact h 3
  · rintro ⟨h,k⟩ i
    fin_cases i
    · exact h 0
    · exact h 1
    · exact k 0
    · exact k 1

theorem flatten_torus :
    ∃ e : Torus ≃ₜ StandardTorus 4, ∀ x, e (q x) = modOne (flatten x) := by
  apply matching_quotients q_quotient (modOne_quotient.comp flatten.toHomeomorph.isQuotientMap)
  intro x y
  change q x = q y ↔ modOne (flatten x) = modOne (flatten y)
  rw [q_eq,modOne_eq,← map_sub,flatten_grid]

variable (A : SL)

def standardLift : RealCoords 4 ≃L[ℝ] RealCoords 4 :=
  (flatten.symm.trans (lift (linear A))).trans flatten

theorem standard_grid (x : RealCoords 4) : IntegerPoint (standardLift A x) ↔ IntegerPoint x := by
  change IntegerPoint (flatten (lift (linear A) (flatten.symm x))) ↔ _
  rw [flatten_grid,grid_iff,← flatten_grid,flatten.apply_symm_apply]

theorem standard_eigen (z : ℂ)
    (hz : RealEigenvalue (standardLift A).toLinearEquiv.toLinearMap z) :
    RealEigenvalue (lift (linear A)).toLinearEquiv.toLinearMap z := by
  obtain ⟨x,y,hne,hx,hy⟩ := hz
  have hn {v : RealCoords 4} (h : v ≠ 0) : flatten.symm v ≠ 0 :=
    fun he => h (flatten.symm.injective (he.trans (map_zero _).symm))
  refine ⟨_,_,hne.imp hn hn,?_,?_⟩
  · change flatten (lift (linear A) (flatten.symm x)) = _ at hx
    apply flatten.injective
    rw [map_sub,map_smul,map_smul,flatten.apply_symm_apply,flatten.apply_symm_apply]
    exact hx
  · change flatten (lift (linear A) (flatten.symm y)) = _ at hy
    apply flatten.injective
    rw [map_add,map_smul,map_smul,flatten.apply_symm_apply,flatten.apply_symm_apply]
    exact hy

def trivialAction : Unit →* (StandardTorus 4 ≃ₜ StandardTorus 4) := 1

theorem trivial_orbits :
    ∃ b : StandardTorus 4 ≃ₜ Orbit.Space trivialAction, ∀ x, b x = Orbit.mk trivialAction x := by
  apply matching_quotients (Homeomorph.refl (StandardTorus 4)).isQuotientMap
    (Orbit.quotient trivialAction)
  intro x y
  rw [Orbit.eq]
  change x = y ↔ ∃ _ : Unit, y = x
  simp [eq_comm]

namespace Spectrum
variable {A} (D : Spectrum A)

theorem classification :
    Nonempty (TorusClassification (toral A) 4 Unit D.r) := by
  obtain ⟨e,he⟩ := flatten_torus
  obtain ⟨b,hb⟩ := trivial_orbits
  let T := (e.symm.trans (toral A)).trans e
  let f := (b.symm.trans T).trans b
  have ht (z : Space) : T (e (q z)) = e (q (lift (linear A) z)) := by
    change e (toral A (e.symm (e (q z)))) = _
    rw [e.symm_apply_apply,toral_apply]
  refine ⟨{
    finite := inferInstance
    action := trivialAction
    free := fun g _ _ => Subsingleton.elim g 1
    affine := fun _ => ⟨AffineEquiv.refl ℝ _,fun _ => rfl⟩
    covering := Orbit.covering trivialAction (fun g _ _ => Subsingleton.elim g 1)
    lift := standardLift A
    integral := standard_grid A
    hyperbolic := fun z h => D.hyperbolic z (standard_eigen A z h)
    stable := fun z h => D.stable_rate z (standard_eigen A z h)
    toral := T
    linear_lift := ?_
    model := f
    descends := ?_
    conj := e.trans b
    conjugacy := ?_ }⟩
  · intro x
    change T (modOne x) = modOne (flatten (lift (linear A) (flatten.symm x)))
    simpa only [he,flatten.apply_symm_apply] using ht (flatten.symm x)
  · intro x
    rw [← hb,← hb]
    change b (T (b.symm (b x))) = _
    rw [b.symm_apply_apply]
  · intro x
    change b (e (toral A x)) = b (T (b.symm (b (e x))))
    rw [b.symm_apply_apply]
    change b (e (toral A x)) = b (e (toral A (e.symm (e x))))
    rw [e.symm_apply_apply]

end Spectrum
end OneSided.Jordan
