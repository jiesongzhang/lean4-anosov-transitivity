module

public import OneSided.IntrinsicBoxes

/-!
# From a single product scale to two-sided shadowing

The two closed orbit cores may have different radii. Each radius is an
expansivity constant, so a bracket over the diagonal is the center itself.
Compactness then forces all brackets near the diagonal to be uniformly
close to both centers. Contraction and the Bowen–Walters theorem finish
the passage to shadowing.
-/

@[expose] public section

open Set Metric
namespace OneSided

variable {M : Type} [MetricSpace M] {g : M ≃ₜ M}

/-- The two full orbit cores intersect whenever their centers are sufficiently close. -/
def FixedScale (R : OrbitRates g) (U : OrbitRates g.symm) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ x y, dist x y < ε →
    (orbitCore g R.γ x ∩ orbitCore g.symm U.γ y).Nonempty

namespace OrbitRates

/-- A bracket over the diagonal equals its center even at the original radii. -/
theorem diagonal (R : OrbitRates g) (U : OrbitRates g.symm) {w x : M}
    (hs : w ∈ orbitCore g R.γ x) (hu : w ∈ orbitCore g.symm U.γ x) : w = x := by
  have he : Dynamics.IsTwoSidedExpansiveWith (max R.γ U.γ) g := by
    rcases le_total R.γ U.γ with h | h
    · rw [max_eq_right h]
      exact Dynamics.isTwoSidedExpansiveWith_symm_iff.mp U.expansive
    · rw [max_eq_left h]
      exact R.expansive
  apply he.2
  intro n
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, Dynamics.homeomorph_zpow_natCast_eq_iterate,
      Dynamics.homeomorph_zpow_natCast_eq_iterate]
    exact (hs m).trans (le_max_left _ _)
  | negSucc m =>
    rw [show Int.negSucc m = -((m + 1 : ℕ) : ℤ) from rfl,
      ← Dynamics.homeomorph_symm_zpow_apply, ← Dynamics.homeomorph_symm_zpow_apply,
      Dynamics.homeomorph_zpow_natCast_eq_iterate, Dynamics.homeomorph_zpow_natCast_eq_iterate]
    exact (hu (m + 1)).trans (le_max_right _ _)

theorem shrink_core (R : OrbitRates g) {x w : M} (hw : w ∈ orbitCore g R.γ x)
    {r : ℝ} (hr : dist w x ≤ r) : w ∈ orbitCore g r x := by
  intro n
  have hx : x ∈ orbitCore g R.γ x := fun _ => by rw [dist_self]; exact R.radius_pos.le
  exact (R.contract x w x hw hx n).trans
    ((mul_le_of_le_one_left dist_nonneg (pow_le_one₀ R.nonneg R.lt.le)).trans hr)

private theorem closed_core {X : Type} [TopologicalSpace X] (R : OrbitRates g)
    {x w : X → M} (hx : Continuous x) (hw : Continuous w) :
    IsClosed {p : X | w p ∈ orbitCore g R.γ (x p)} := by
  change IsClosed {p : X | ∀ n : ℕ, dist (g^[n] (w p)) (g^[n] (x p)) ≤ R.γ}
  rw [ofPred_forall]
  exact isClosed_iInter fun n => isClosed_le
    (((g.continuous.iterate n).comp hw).dist ((g.continuous.iterate n).comp hx)) continuous_const

/-- Every intersection point of the original cores is close to both
centers when the centers are close. No existence assumption is needed. -/
theorem near_diagonal [CompactSpace M] (R : OrbitRates g) (U : OrbitRates g.symm)
    {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y, dist x y < δ → ∀ w ∈ orbitCore g R.γ x ∩ orbitCore g.symm U.γ y,
      dist w x < r ∧ dist w y < r := by
  let K := {p : M × M × M | p.2.2 ∈ orbitCore g R.γ p.1 ∧
    p.2.2 ∈ orbitCore g.symm U.γ p.2.1 ∧ r ≤ max (dist p.2.2 p.1) (dist p.2.2 p.2.1)}
  have hc : IsCompact K := by
    apply IsClosed.isCompact
    unfold K
    rw [ofPred_and, ofPred_and]
    exact (R.closed_core continuous_fst continuous_snd.snd).inter
      ((U.closed_core continuous_snd.fst continuous_snd.snd).inter
        (isClosed_le continuous_const ((continuous_snd.snd.dist continuous_fst).max
          (continuous_snd.snd.dist continuous_snd.fst))))
  have hd : Continuous (fun p : M × M × M => dist p.1 p.2.1) :=
    continuous_fst.dist continuous_snd.fst
  have hpos : ∀ p ∈ K, 0 < dist p.1 p.2.1 := by
    rintro ⟨x, y, w⟩ ⟨hs, hu, hmax⟩
    apply dist_pos.mpr
    intro he
    change x = y at he
    subst y
    have heq : w = x := R.diagonal U hs hu
    change r ≤ max (dist w x) (dist w x) at hmax
    rw [heq, dist_self, max_self] at hmax
    exact hr.not_ge hmax
  obtain ⟨δ, hδ, hmin⟩ := hc.exists_forall_le' hd.continuousOn hpos
  refine ⟨δ, hδ, ?_⟩
  intro x y hxy w hw
  apply max_lt_iff.mp
  exact lt_of_not_ge fun h => hxy.not_ge (hmin (x, y, w) ⟨hw.1, hw.2, h⟩)

end OrbitRates

namespace FixedScale

variable {R : OrbitRates g} {U : OrbitRates g.symm} [CompactSpace M]

/-- Fixed radii suffice for arbitrarily small canonical coordinates. -/
theorem canonical (h : FixedScale R U) : Dynamics.HasCanonicalCoordinates g := by
  obtain ⟨ε, hε, hB⟩ := h
  intro r hr
  obtain ⟨δ, hδ, hnear⟩ := R.near_diagonal U hr
  refine ⟨min ε δ, lt_min hε hδ, ?_⟩
  intro x y hxy
  obtain ⟨he, hd⟩ := lt_min_iff.mp hxy
  obtain ⟨w, hw⟩ := hB x y he
  obtain ⟨hx, hy⟩ := hnear x y hd w hw
  rw [localStableSet_eq_orbitCore, localUnstableSet_eq_orbitCore]
  exact ⟨w, R.shrink_core hw.1 hx.le, U.shrink_core hw.2 hy.le⟩

theorem topologicalAnosov (h : FixedScale R U) : Dynamics.IsTopologicalAnosov g :=
  Dynamics.isTopologicalAnosov_iff_hasCanonicalCoordinates.mpr ⟨⟨R.γ, R.expansive⟩, h.canonical⟩

theorem shadowing (h : FixedScale R U) : Dynamics.HasTwoSidedShadowing g :=
  h.topologicalAnosov.hasTwoSidedShadowing

end FixedScale
end OneSided
