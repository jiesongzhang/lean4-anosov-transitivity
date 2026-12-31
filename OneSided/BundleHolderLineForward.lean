module

public import OneSided.BundleHolderLineMetric
public import OneSided.TranslationQuotient

/-!
# A stable line gives a toral automorphism

Even one stable fiber of dimension one suffices. The statement uses
the full standard torus with a unimodular integral matrix and conjugates
the original diffeomorphism at time one.
-/

@[expose] public section
open Manifold Bundle Function Module Matrix
open scoped ContDiff
namespace OneSided.AnosovSplitting

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [ConnectedSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (A : AnosovSplitting I f S U)
    (hf : COneHolder I f) (hi : MDifferentiable I I f.symm)

local notation "d" => finrank ℝ W

include A hf hi

theorem torus_of_stable_line (x : M) (hx : finrank ℝ (S x) = 1)
    (growth : GrowthTheorem) :
    Mixing f ∧ ∃ (H : M ≃ₜ StandardTorus d) (T : StandardTorus d ≃ₜ StandardTorus d)
      (B : (Matrix (Fin d) (Fin d) ℤ)ˣ) (r : ℝ), 0 < r ∧ r < 1 ∧
      (∀ y, H (f y) = T (H y)) ∧
      (∀ v, T (modOne v) = modOne (B.val.map (Int.castRingHom ℝ) *ᵥ v)) ∧
      (∀ z : ℂ, (B.val.charpoly.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ = r ∨ 1 < ‖z‖) := by
  obtain ⟨hm,Δ,_,r,hr,hr',⟨C⟩⟩ := A.classification_line_at_alpha hf hi x hx growth
  obtain ⟨H,T,B,hH,hT,hB⟩ := C.of_translations (A.translations_of_line_at hf hi x hx C)
  exact ⟨hm,H,T,B,r,hr,hr',hH,hT,hB⟩

end OneSided.AnosovSplitting
