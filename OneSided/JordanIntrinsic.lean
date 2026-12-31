module

public import OneSided.JordanRealization
public import OneSided.JordanExact

/-!
# Distortion for the flat Riemannian distance

Changing from the product metric on the four circles to the path distance
of the flat Riemannian metric preserves the charts and the derivative.
The formulas below use the path distance throughout.
-/

@[expose] public section
noncomputable section
namespace OneSided.Jordan
open Manifold Bundle FlatTorus Filter Topology
open scoped ContDiff
local notation "I" => 𝓘(ℝ,Space)

namespace Spectrum
variable {A : SL} (D : Spectrum A)

theorem exact_Ks (n : ℕ) :
    stableSpace.Ks (diff A) (diff_inverse A) n = stretch ((n:ℝ)/D.r)^2 := by
  rw [D.actual_Ks,D.Ks_power,power_exact]

/-- Data with the distance induced by the smooth flat metric.
The Riemannian distance has the original torus topology. -/
def RiemannianExample : Prop :=
  letI : MetricSpace Torus := Intrinsic.distance
  letI : PseudoEMetricSpace Torus :=
    @PseudoMetricSpace.toPseudoEMetricSpace Torus Intrinsic.distance.toPseudoMetricSpace
  IsRiemannianManifold I Torus ∧
  CompactSpace Torus ∧ ConnectedSpace Torus ∧
  IsManifold I ∞ Torus ∧
  IsContMDiffRiemannianBundle I ∞ Space (fun x : Torus => TangentSpace I x) ∧
  ContMDiff I I 2 (toral A) ∧ ContMDiff I I 2 (toral A).symm ∧
  AnosovSplitting I (toral A) (fiber (axis D.v)) (fiber (axis D.w)) ∧
  (∀ x : Torus, Module.finrank ℝ (stableSpace I (toral A) x) = 2) ∧
  (∀ n : ℕ, ∀ x : Torus, FiberCocycle.condition
    (stableSpace.restriction (diff A) (diff_inverse A) n x) = stretch ((n:ℝ)/D.r)^2) ∧
  stableSpace.Equation11 (diff A) (diff_inverse A) ∧
  ¬ BddAbove (Set.range (stableSpace.Ks (diff A) (diff_inverse A)))

set_option backward.isDefEq.respectTransparency false in
theorem riemannian : D.RiemannianExample := by
  let _ : MetricSpace Torus := Intrinsic.distance
  let _ : PseudoEMetricSpace Torus :=
    @PseudoMetricSpace.toPseudoEMetricSpace Torus Intrinsic.distance.toPseudoMetricSpace
  refine ⟨Intrinsic.riemannian,inferInstance,inferInstance,smoothTorus,smoothBundle,
    smooth₂ A,smooth₂_inverse A,?_,?_,?_,?_,?_⟩
  · exact flatAtlas.splitting (semiconj A) norm_tangent D.split
      (invariant_of_map (maps_axis (linear A) D.pos D.stable))
      (invariant_of_map (maps_axis (linear A) (inv_pos.mpr D.pos) D.unstable)) D.bounds
  · exact D.rank_stable
  · intro n x
    exact (D.actual_growth.1 n x).trans ((D.Ks_power n).trans (power_exact D.pos n))
  · exact D.actual_equation11
  · exact D.actual_unbounded

end Spectrum
end OneSided.Jordan
