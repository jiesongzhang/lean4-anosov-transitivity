module

public import OneSided.BundleHolderLineSplitting
public import OneSided.InverseTorus

/-!
# Forward boundedness is contraction

A hyperbolic linear map has no nonzero bounded two-sided orbit.
Compactness gives a uniform finite time at which every point of a
closed annulus leaves a prescribed ball in at least one time direction.
An orbit bounded in forward time must therefore converge to zero.
-/

@[expose] public section
open Filter Function Topology Module Metric Set
namespace OneSided.TorusLine

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {A : X ≃L[ℝ] X} (hA : LiftHyperbolic A.toLinearEquiv.toLinearMap)

include hA

theorem finite_window (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ x : X, (∀ i ≤ N, ‖(A^i) x‖ ≤ K ∧ ‖(A.symm^i) x‖ ≤ K) → ‖x‖ < ε := by
  let Q := closedBall (0 : X) K ∩ {x | ε ≤ ‖x‖}
  have hc : IsCompact Q := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  let U (i : ℕ) := {x : X | K < ‖(A^i) x‖ ∨ K < ‖(A.symm^i) x‖}
  have ho (i) : IsOpen (U i) :=
    (isOpen_lt continuous_const (A^i).continuous.norm).union
      (isOpen_lt continuous_const (A.symm^i).continuous.norm)
  have hsub : Q ⊆ ⋃ i, U i := by
    intro x hx
    by_contra hn
    have h (i) : ‖(A^i) x‖ ≤ K ∧ ‖(A.symm^i) x‖ ≤ K :=
      ⟨le_of_not_gt fun hu => hn (mem_iUnion.mpr ⟨i,Or.inl hu⟩),
        le_of_not_gt fun hu => hn (mem_iUnion.mpr ⟨i,Or.inr hu⟩)⟩
    have hz := two_sided_zero hA (x := x) ⟨K,fun i => (h i).1⟩ ⟨K,fun i => (h i).2⟩
    have he : ε ≤ ‖x‖ := hx.2
    rw [hz,norm_zero] at he
    exact hε.not_ge he
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover U ho hsub
  refine ⟨s.sup id,fun x hx => ?_⟩
  by_contra! he
  have h₀ : ‖x‖ ≤ K := by simpa only [pow_apply,iterate_zero_apply] using (hx 0 (Nat.zero_le _)).1
  obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp (hs (show x ∈ Q from ⟨mem_closedBall_zero_iff.mpr h₀,he⟩))
  obtain ⟨hf,hb⟩ := hx i (Finset.le_sup (f := id) hi)
  exact (show K < ‖(A^i) x‖ ∨ K < ‖(A.symm^i) x‖ from h).elim hf.not_gt hb.not_gt

theorem bounded_iff_tendsto (x : X) :
    x ∈ bounded A ↔ Tendsto (fun i : ℕ => A^[i] x) atTop (𝓝 0) := by
  constructor
  · rintro ⟨K,hK⟩
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := finite_window hA K hε
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [dist_zero_right,← pow_apply]
    apply hN
    intro i hi
    constructor
    · exact show ‖(A^i * A^n) x‖ ≤ K from (by rw [← pow_add]; exact hK _)
    · have hei := (show LeftInverse (⇑A.symm) (⇑A) from A.symm_apply_apply).iterate i
      rw [pow_apply,pow_apply,show A^[n] x = A^[i] (A^[n-i] x) by
        rw [← iterate_add_apply,Nat.add_sub_of_le (hi.trans hn)],hei,← pow_apply]
      exact hK _
  · intro h
    obtain ⟨K,hK⟩ := h.norm.bddAbove_range
    exact ⟨K,fun i => by rw [pow_apply]; exact hK (mem_range_self _)⟩

theorem backward_bounded_iff_tendsto (x : X) :
    x ∈ bounded A.symm ↔ Tendsto (fun i : ℕ => A.symm^[i] x) atTop (𝓝 0) := by
  apply bounded_iff_tendsto
  intro z hz he
  apply hA z⁻¹ (RealEigenvalue.inverse hz)
  rw [norm_inv,he,inv_one]

end OneSided.TorusLine
