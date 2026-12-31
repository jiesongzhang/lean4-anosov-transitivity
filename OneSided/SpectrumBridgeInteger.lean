module

public import OneSided.VectorModelRealization
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Extension of integer lattice automorphisms

An explicit abelian completion only needs extension of scalars on
integer matrices. The inverse equations are verified on the real basis.
-/

@[expose] public section
noncomputable section
open Function Set
namespace OneSided.SpectrumBridge.Integer
open LogCoordinates

variable {d : ℕ}

def chart (d : ℕ) : GroupChart (Fin d → ℝ) (Multiplicative (Fin d → ℝ)) where
  Exp := Homeomorph.ofAdd
  zero := rfl
  line x s t := congrArg Multiplicative.ofAdd (add_smul s t x)
  smooth := by
    change ContDiff ℝ 1 (fun p : (Fin d → ℝ) × (Fin d → ℝ) => p.1 + p.2)
    exact contDiff_fst.add contDiff_snd

def cast (x : Fin d → ℤ) : Fin d → ℝ := fun i => x i

theorem cast_injective : Injective (@cast d) :=
  fun _ _ h => funext fun i => Int.cast_injective (congrFun h i)

def realMap (f : (Fin d → ℤ) ≃+ (Fin d → ℤ)) :
    (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
  ((LinearMap.toMatrix' f.toIntLinearEquiv.toLinearMap).map (Int.castRingHom ℝ)).toLin'

theorem realMap_cast (f : (Fin d → ℤ) ≃+ (Fin d → ℤ)) (x : Fin d → ℤ) :
    realMap f (cast x) = cast (f x) := by
  let A := LinearMap.toMatrix' f.toIntLinearEquiv.toLinearMap
  have he : A.mulVec x = f x := LinearMap.toMatrix'_mulVec _ _
  change Matrix.toLin' (A.map (Int.castRingHom ℝ)) _ = _
  rw [← he,Matrix.toLin'_apply]
  funext i
  simp [cast,Matrix.mulVec,dotProduct]


theorem realMap_inv (f : (Fin d → ℤ) ≃+ (Fin d → ℤ)) :
    LeftInverse (realMap f.symm) (realMap f) := by
  have h : (realMap f.symm).comp (realMap f) = LinearMap.id := by
    apply (Pi.basisFun ℝ (Fin d)).ext
    intro i
    have he : Pi.basisFun ℝ (Fin d) i = cast (Pi.single i 1) := by
      funext j
      simp [Pi.basisFun_apply,cast,Pi.single_apply]
    rw [he,LinearMap.comp_apply,realMap_cast,realMap_cast,f.symm_apply_apply,LinearMap.id_apply]
  exact fun x => DFunLike.congr_fun h x

def extension (f : (Fin d → ℤ) ≃+ (Fin d → ℤ)) :
    Multiplicative (Fin d → ℝ) ≃ₜ* Multiplicative (Fin d → ℝ) where
  toFun x := Multiplicative.ofAdd (realMap f x.toAdd)
  invFun x := Multiplicative.ofAdd (realMap f.symm x.toAdd)
  left_inv x := congrArg Multiplicative.ofAdd (realMap_inv f x.toAdd)
  right_inv x := congrArg Multiplicative.ofAdd (realMap_inv f.symm x.toAdd)
  map_mul' x y := congrArg Multiplicative.ofAdd (map_add (realMap f) x.toAdd y.toAdd)
  continuous_toFun := (realMap f).continuous_of_finiteDimensional
  continuous_invFun := (realMap f.symm).continuous_of_finiteDimensional

end OneSided.SpectrumBridge.Integer
