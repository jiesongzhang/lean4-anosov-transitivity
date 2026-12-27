module

public import OneSided.Bracket
public import PaperLib.Dynamics.TopologicalAnosovRigidity.Shadowing.BowenWalters

/-!
# Orbit brackets from PaperLib's two-sided shadowing theorem

The closed orbit cores use natural iterates and the opposite argument
order for distance. The conversions below preserve the radius exactly.
The existence of a bracket uses shadowing alone. Its uniqueness requires
the additional expansivity constant.
-/

@[expose] public section

namespace OneSided

variable {M : Type} [MetricSpace M] {g : M ≃ₜ M} {γ : ℝ}

theorem localStableSet_eq_orbitCore (g : M ≃ₜ M) (γ : ℝ) (x : M) :
    Dynamics.localStableSet g γ x = orbitCore g γ x := by
  ext y
  rw [Dynamics.mem_localStableSet_iff]
  apply forall_congr'
  intro n
  rw [Dynamics.homeomorph_zpow_natCast_eq_iterate,
    Dynamics.homeomorph_zpow_natCast_eq_iterate, dist_comm]

theorem localUnstableSet_eq_orbitCore (g : M ≃ₜ M) (γ : ℝ) (y : M) :
    Dynamics.localUnstableSet g γ y = orbitCore g.symm γ y := by
  rw [Dynamics.localUnstableSet_eq_localStableSet_symm, localStableSet_eq_orbitCore]

theorem mem_stableSet_iff_asymptotic (g : M ≃ₜ M) (x y : M) :
    y ∈ Dynamics.stableSet g x ↔ Asymptotic g y x := by
  rw [Dynamics.mem_stableSet_iff, Asymptotic]
  simp only [Dynamics.homeomorph_zpow_natCast_eq_iterate, dist_comm]

theorem mem_unstableSet_iff_asymptotic (g : M ≃ₜ M) (x y : M) :
    y ∈ Dynamics.unstableSet g x ↔ Asymptotic g.symm y x := by
  rw [Dynamics.unstableSet_eq_stableSet_symm, mem_stableSet_iff_asymptotic]

/-- Construct the local intersection required by the orbit bracket at
any prescribed positive radius. No compactness or smoothness is used. -/
theorem bracket_of_shadowing (hs : Dynamics.HasTwoSidedShadowing g) (hγ : 0 < γ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x y, dist x y < ε →
      (orbitCore g γ x ∩ orbitCore g.symm γ y).Nonempty := by
  simpa only [localStableSet_eq_orbitCore, localUnstableSet_eq_orbitCore] using
    hs.hasCanonicalCoordinates γ hγ

/-- At half an expansivity scale or smaller, a local bracket is unique. -/
theorem bracket_subsingleton {c : ℝ} (he : Dynamics.IsTwoSidedExpansiveWith c g)
    (hγ : 2 * γ ≤ c) (x y : M) :
    (orbitCore g γ x ∩ orbitCore g.symm γ y).Subsingleton := by
  simpa only [localStableSet_eq_orbitCore, localUnstableSet_eq_orbitCore] using
    he.subsingleton_localStableSet_inter_localUnstableSet hγ x y

end OneSided
