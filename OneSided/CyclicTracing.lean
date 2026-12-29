module

public import OneSided.ConeRates
public import OneSided.FixedScale
public import OneSided.Closing

/-!
# From two-sided tracing to periodic and exponential closing

For any permutation of an index set, lift the approximate orbit through
each index to all integer times. Shadow the lifts independently. Expansivity
forces their tracing points to transform equivariantly. In particular the
tracing orbit of a cycle closes at its prescribed length. The three-time
estimate then yields exponential tracking without a further rate hypothesis.
-/

@[expose] public section

open Function

namespace OneSided

variable {M : Type} [MetricSpace M] {g : M ≃ₜ M}

/-- A single error threshold works for all permutations, even with
infinitely many cycles or infinite orbits. -/
theorem permutation_shadowing (h : Dynamics.IsTopologicalAnosov g) (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {ι : Type} (σ : Equiv.Perm ι) (q : ι → M),
      (∀ i, dist (g (q i)) (q (σ i)) < δ) →
        ∃ j : ι → M, Semiconj j σ g ∧ ∀ i, dist (j i) (q i) < η := by
  obtain ⟨c, hc⟩ := h.1
  let ε := min η (c / 2)
  obtain ⟨δ, hδ, hs⟩ := h.2 ε (lt_min hη (half_pos hc.1))
  refine ⟨δ, hδ, ?_⟩
  intro ι σ q hq
  let ξ (i : ι) (k : ℤ) := q ((σ ^ k) i)
  have hp (i : ι) : Dynamics.IsTwoSidedPseudoOrbit g δ (ξ i) := by
    refine ⟨hδ, fun k => ?_⟩
    unfold ξ
    rw [add_comm k, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    exact hq _
  choose j hj using fun i => hs (ξ i) (hp i)
  refine ⟨j, ?_, fun i => ?_⟩
  · intro i
    apply hc.2
    intro k
    have h₁ := (hj (σ i)).2 k
    have h₂ := (hj i).2 (k+1)
    have shift : ξ i (k+1) = ξ (σ i) k := by
      unfold ξ
      rw [zpow_add, zpow_one, Equiv.Perm.mul_apply]
    rw [shift, Dynamics.homeomorph_zpow_add_apply, zpow_one] at h₂
    exact (dist_triangle_right _ _ (ξ (σ i) k)).trans
      ((add_le_add (lt_min_iff.mp h₁).2.le (lt_min_iff.mp h₂).2.le).trans_eq (add_halves c))
  · have h₀ := (lt_min_iff.mp ((hj i).2 0)).1
    simpa only [ξ, zpow_zero, Homeomorph.one_apply, Equiv.Perm.one_apply] using h₀

/-- Rotations of `Fin n` give cyclic shadowing with uniform constants. -/
theorem cyclicShadowing_of_topologicalAnosov (h : Dynamics.IsTopologicalAnosov g) :
    CyclicShadowing g := by
  intro η hη
  obtain ⟨δ, hδ, hs⟩ := permutation_shadowing h η hη
  exact ⟨δ, hδ, fun n _ => hs (finRotate n)⟩

namespace LocalHyperbolicity

variable (D : LocalHyperbolicity g)

/-- The comparison is with the center, so one can use the full radius. -/
theorem contractingCores (hs : Dynamics.HasTwoSidedShadowing g) :
    ∃ ε, ContractingCores g D.δ ε D.θ := by
  obtain ⟨ε, hε, hb⟩ := bracket_of_shadowing hs D.radius_pos
  exact ⟨ε, D.radius_pos, hε, D.pos.le, D.lt, hb, fun _ _ h => D.contract_pair h,
    fun _ _ h => D.symm.contract_pair h⟩

variable [CompactSpace M]

/-- Two-sided shadowing closes near returns with the original rate of
the three-time estimate. No modulus of shadowing is assumed. -/
theorem exponential_closing (hs : Dynamics.HasTwoSidedShadowing g) :
    ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, 0 < n → ∀ x, dist (g^[n] x) x < δ →
      ∃ p, IsPeriodicPt g n p ∧
        ∀ i ≤ n, dist (g^[i] x) (g^[i] p) ≤ η * D.θ ^ min i (n-i) := by
  obtain ⟨ε, hc⟩ := D.contractingCores hs
  exact hc.exponential_closing
    (cyclicShadowing_of_topologicalAnosov ⟨⟨_, D.forward.expansive⟩, hs⟩)

/-- A single local intersection scale supplies shadowing as well. -/
theorem exponential_closing_of_fixedScale (hb : FixedScale D.forward D.backward) :
    ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, 0 < n → ∀ x, dist (g^[n] x) x < δ →
      ∃ p, IsPeriodicPt g n p ∧
        ∀ i ≤ n, dist (g^[i] x) (g^[i] p) ≤ η * D.θ ^ min i (n-i) :=
  D.exponential_closing hb.shadowing

end LocalHyperbolicity

end OneSided
