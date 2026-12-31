module

public import OneSided.JordanLift
public import OneSided.FiberProducts
public import Mathlib.Topology.Algebra.Module.Equiv.Submodule

/-!
# The norm on the actual invariant subspace

The coordinate identification from the Euclidean plane onto the two
copies of an eigenline is an isometry for a unit eigenvector. Both
operator norms of the restriction are consequently the ones computed
for the two-dimensional Jordan block.
-/

@[expose] public section
noncomputable section
namespace OneSided.Jordan
open Function Module

variable {v : Plane} {r : ℝ} (C : Plane ≃L[ℝ] Plane)

/-- The orthonormal coordinates determined by v. -/
def coordinates (hv : ‖v‖ = 1) : Plane ≃ₗᵢ[ℝ] axis v :=
  let i : Plane →ₗᵢ[ℝ] axis v :=
    { (frame v).rangeRestrict with
      norm_map' := fun x => show ‖frame v x‖ = ‖x‖ by rw [frame_norm,hv,one_mul] }
  LinearIsometryEquiv.ofSurjective i (by
    rintro ⟨z,x,hx⟩
    exact ⟨x,Subtype.ext hx⟩)

theorem coordinates_val (hv : ‖v‖ = 1) (x : Plane) :
    (coordinates hv x).val = frame v x := rfl

theorem lift_pow (n : ℕ) (z : Space) : (lift C ^ n) z = (lift C)^[n] z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',iterate_succ_apply',← ih]
    rfl

theorem maps_axis (hr : 0 < r) (h : C v = r • v) (n : ℕ) :
    (axis v).map ((lift C ^ n : Space ≃L[ℝ] Space) : Space →ₗ[ℝ] Space) = axis v := by
  ext y
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨power hr n x,((lift_pow C n _).trans (invariant_iterate C hr h n x)).symm⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨z,rfl⟩ := (power hr n).surjective x
    exact ⟨_,⟨z,rfl⟩,(lift_pow C n _).trans (invariant_iterate C hr h n z)⟩

def restriction (hr : 0 < r) (h : C v = r • v) (n : ℕ) : axis v ≃L[ℝ] axis v :=
  (lift C ^ n).ofSubmodules _ _ (maps_axis C hr h n)

theorem restriction_formula (hv : ‖v‖ = 1) (hr : 0 < r) (h : C v = r • v)
    (n : ℕ) (x : Plane) :
    restriction C hr h n (coordinates hv x) =
      coordinates hv (r^n • vec (x 0 + (n:ℝ)/r * x 1) (x 1)) :=
  Subtype.ext ((lift_pow C n _).trans (invariant_iterate C hr h n x))

theorem condition (hv : ‖v‖ = 1) (hr : 0 < r) (h : C v = r • v) (n : ℕ) :
    FiberCocycle.condition (restriction C hr h n) = distortion (power hr n) := by
  rw [← FiberCocycle.inFrames_distortion (coordinates hv).symm (coordinates hv).symm]
  apply congrArg distortion
  apply ContinuousLinearEquiv.ext
  funext x
  apply (coordinates hv).injective
  change coordinates hv ((coordinates hv).symm (restriction C hr h n (coordinates hv x))) = _
  rw [LinearIsometryEquiv.apply_symm_apply,restriction_formula C hv hr h,power_apply]

end OneSided.Jordan
