module

public import OneSided.Canonical
public import OneSided.Source

/-!
# A transitive source from topological Anosov dynamics

PaperLib gives canonical coordinates from two-sided shadowing and uniform
shrinking of the corresponding plaques from compactness and expansivity.
These are exactly the ingredients for the source argument. No geometric
rate, leaf metric or differentiability assumption is required.
-/

@[expose] public section

namespace OneSided

variable {M : Type} [MetricSpace M] [CompactSpace M] {g : M ≃ₜ M}

/-- Uniform plaque contraction in the natural-iterate formulation. -/
theorem coreDecay_of_expansive {c γ : ℝ} (he : Dynamics.IsTwoSidedExpansiveWith c g)
    (hγ : γ ≤ c) : CoreDecay g γ := by
  intro δ hδ
  obtain ⟨N,hN⟩ := he.exists_uniform_plaque_contraction hγ hδ
  refine ⟨N, fun n hn x w hw => ?_⟩
  rw [← localStableSet_eq_orbitCore] at hw
  simpa only [Dynamics.homeomorph_zpow_natCast_eq_iterate] using (hN n hn x).1 w hw

/-- A nonempty compact topological Anosov system is transitive or admits
a proper repeller with arbitrarily late relative backward visits. -/
theorem transitive_or_repeller_of_topologicalAnosov [Nonempty M]
    (hg : Dynamics.IsTopologicalAnosov g) : Transitive g ∨ Nonempty (Repeller g) := by
  obtain ⟨c,he⟩ := hg.isTwoSidedExpansive
  obtain ⟨ε,hε,hb⟩ := bracket_of_shadowing hg.hasTwoSidedShadowing he.1
  have B : UniformBrackets g c ε :=
    ⟨hε, hb, coreDecay_of_expansive (Dynamics.isTwoSidedExpansiveWith_symm_iff.mpr he) le_rfl⟩
  exact B.transitive_or_repeller (coreDecay_of_expansive he le_rfl)

end OneSided
