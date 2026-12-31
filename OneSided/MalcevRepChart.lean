module

public import OneSided.MalcevRepGroup
public import OneSided.MalcevRepLog
public import OneSided.MalcevRepExtension
public import OneSided.VectorModelMetric

/-!
# A simply connected nilpotent model and a discrete embedding

Logarithmic coordinates furnish the required differentiable group law.
The original coordinates identify the embedded subgroup exactly with
the integer grid, so discreteness follows directly.
-/

@[expose] public section
noncomputable section
namespace OneSided.MalcevRep
open Function Set

variable {n : ℕ} (M : RealLaw n)

def RealLaw.exponential : Vec n ≃ₜ Point M :=
  let e : Vec n ≃ₜ Vec n := ⟨⟨M.exp,M.log,M.log_exp,M.exp_log⟩,
    M.exp_poly.smooth.continuous,M.log_poly.smooth.continuous⟩
  e.trans (Point.coords M).symm

def RealLaw.chart : LogCoordinates.GroupChart (Vec n) (Point M) where
  Exp := M.exponential
  zero := Point.ext M.exp_zero
  line x s t := Point.ext (M.line x s t)
  smooth := (M.log_poly.comp (M.poly.comp ((M.exp_poly.comp PMap.fst).pair
    (M.exp_poly.comp PMap.snd)))).smooth

namespace Coordinates

variable {Γ : Type*} [Group Γ] (C : Coordinates (⊤ : Subgroup Γ))

def embed : Γ →* Point C.realLaw where
  toFun x := ⟨C.c x⟩
  map_one' := Point.ext C.one
  map_mul' x y := Point.ext (C.c_mul x y)

theorem embed_injective : Injective C.embed := by
  intro x y h
  exact C.inj (Subgroup.mem_top _) (Subgroup.mem_top _) (congrArg Point.val h)

theorem embed_range : (C.embed.range : Set (Point C.realLaw)) =
    Point.val ⁻¹' {x : Vec C.d | Integral x} := by
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    exact C.int a (Subgroup.mem_top _)
  · intro h
    obtain ⟨a,-,ha⟩ := C.onto x.val h
    exact ⟨a,Point.ext ha⟩

theorem embed_discrete : IsDiscrete (C.embed.range : Set (Point C.realLaw)) := by
  rw [C.embed_range]
  exact (discrete_grid _).preimage (Point.coords C.realLaw).continuous.continuousOn
    (Point.coords C.realLaw).injective

end Coordinates
end OneSided.MalcevRep
