module

public import OneSided.RootCountSpectrum
public import OneSided.BundleHolderLine

/-!
# Stable and unstable ranks equal the algebraic root counts

For any torus classification of the given diffeomorphism, count the
roots of the very matrix inducing its torus map. Its real action agrees
with the linear lift by uniqueness of lifts based at zero. No assumption
on the distortion, simplicity or realness of the roots is needed here.
-/

@[expose] public section
open Manifold Bundle Function Module Matrix
open scoped ContDiff
namespace OneSided

namespace TorusClassification

variable {n : ℕ} {M Δ : Type*} [TopologicalSpace M] [Group Δ] {r : ℝ}
    {f : M → M} (C : TorusClassification f n Δ r)

/-- The integer matrix inducing the torus map has precisely the
complex characteristic polynomial of the real lift. -/
theorem charpoly_of_toral (B : (Matrix (Fin n) (Fin n) ℤ)ˣ)
    (hB : ∀ v, C.toral (modOne v) = modOne (B.val.map (Int.castRingHom ℝ) *ᵥ v)) :
    B.val.charpoly.map (Int.castRingHom ℂ) =
      C.lift.toLinearEquiv.toLinearMap.charpoly.map (algebraMap ℝ ℂ) := by
  let T := (B.val.map (Int.castRingHom ℝ)).toLin'
  have h : C.lift.toLinearEquiv.toLinearMap = T := by
    apply LinearMap.ext
    intro v
    funext i
    have h0 : C.lift 0 = T 0 := by rw [map_zero,map_zero]
    have e (x : RealCoords n) : modOne (C.lift x) = modOne (T x) :=
      (C.linear_lift x).symm.trans (hB x)
    exact congrFun ((AddCircle.isCoveringMap_coe (1 : ℝ)).eq_of_comp_eq
      ((continuous_apply i).comp C.lift.continuous)
      ((continuous_apply i).comp T.continuous_of_finiteDimensional)
      (funext fun x => congrFun (e x) i) 0 (congrFun h0 i)) v
  rw [h]
  unfold T
  rw [Matrix.charpoly_toLin', Matrix.charpoly_map, Polynomial.map_map,
    show (algebraMap ℝ ℂ).comp (Int.castRingHom ℝ) = Int.castRingHom ℂ from Subsingleton.elim _ _]

end TorusClassification

namespace AnosovSplitting

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [ConnectedSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (A : AnosovSplitting I f S U)
    (hf : COneHolder I f) (hi : MDifferentiable I I f.symm)

include A hf hi

/-- Contracting and expanding roots counted with algebraic multiplicity,
for each tangent fiber and every matrix realizing this time-one model. -/
theorem model_root_count {n : ℕ} {Δ : Type} [Group Δ] {r : ℝ}
    (C : TorusClassification f n Δ r) (B : (Matrix (Fin n) (Fin n) ℤ)ˣ)
    (hB : ∀ v, C.toral (modOne v) = modOne (B.val.map (Int.castRingHom ℝ) *ᵥ v)) (x : M) :
    let p := B.val.charpoly.map (Int.castRingHom ℂ)
    (p.roots.filter (fun z => ‖z‖ < 1)).card = finrank ℝ (S x) ∧
    (p.roots.filter (fun z => 1 < ‖z‖)).card = finrank ℝ (U x) := by
  obtain ⟨P,Q,hc,hp,hq,hs,hu⟩ := A.model_subspaces hf hi C x
  rw [C.charpoly_of_toral B hB, ← hs, ← hu]
  exact RootCount.count_roots C.lift hc hp hq

end AnosovSplitting
end OneSided
