module

import OneSided.Jordan
import OneSided.ClosedClassification

/- A closed, non-uniformly quasiconformal instance of the final entry point.
No growth assumption or auxiliary group/geometry instance is supplied. -/
open OneSided
namespace OneSided.Jordan

theorem apply_theoremA {A : SL} (D : Spectrum A) :
    ¬ BddAbove (Set.range (stableSpace.Ks (diff A) (diff_inverse A))) ∧
    Mixing (toral A) ∧ ∃ (Δ : Type) (_ : Group Δ) (r : ℝ), 0 < r ∧ r < 1 ∧
      Nonempty (TorusClassification (toral A) 4 Δ r) := by
  have dimS : ∀ x : Torus, 2 ≤ Module.finrank ℝ (FlatTorus.fiber (axis D.v) x) := by
    intro x
    rw [D.anosov.stable_eq, D.rank_stable]
  have h := D.anosov.theoremA (smooth₂ A) (smooth₂_inverse A) dimS D.actual_equation11
  rw [rank_four] at h
  exact ⟨D.actual_unbounded,h⟩

theorem cat_classified :
    ¬ BddAbove (Set.range (stableSpace.Ks (diff cat) (diff_inverse cat))) ∧
    Mixing (toral cat) ∧ ∃ (Δ : Type) (_ : Group Δ) (r : ℝ), 0 < r ∧ r < 1 ∧
      Nonempty (TorusClassification (toral cat) 4 Δ r) :=
  apply_theoremA catSpectrum

#print axioms cat_classified
end OneSided.Jordan
