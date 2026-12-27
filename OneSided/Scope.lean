module

public import OneSided.MeasuredCharts

/-!
# Logical scope of the conditional statements

A transitive system has no proper repeller, so a family indexed only
by such repellers can then be supplied by empty elimination. This file
records why the conditional proof still needs an independent construction
of measured slides. None of the metric constructions use this argument.
-/

@[expose] public section

open Set Function
namespace OneSided
variable {M : Type} [MetricSpace M] {g f : M ≃ₜ M} {d : ℕ} {D : ℕ → ℝ}
theorem no_repeller_of_transitive (ht : Transitive g) : IsEmpty (Repeller g) := by
  constructor
  intro P
  have hu : (closure P.V)ᶜ.Nonempty := by
    by_contra h
    apply P.proper
    apply eq_univ_of_forall
    intro x
    have hx : g x ∈ closure P.V := by
      by_contra hn
      exact h ⟨g x,hn⟩
    simpa using P.trapping hx
  obtain ⟨n,x,hx,hv⟩ := transitive_iff.mp ht (closure P.V)ᶜ P.V
    isClosed_closure.isOpen_compl hu P.open_V (P.occupied.mono P.inside)
  have step : ∀ k : ℕ, g^[k] x ∈ P.V → x ∈ P.V := by
    intro k
    induction k with
    | zero => exact fun h => h
    | succ k ih =>
      rw [iterate_succ_apply']
      intro h
      apply ih
      simpa using P.trapping (subset_closure h)
  exact hx (subset_closure (step n hv))

theorem leafGeometry_of_transitive (W : Plaques g) (ht : Transitive g) : Nonempty (LeafGeometry g d D) := by
  have : IsEmpty (Repeller g) := no_repeller_of_transitive ht
  exact ⟨{ W := W
           charts := fun P => isEmptyElim P
           compatible := fun P => isEmptyElim P
           r₀ := fun P => isEmptyElim P
           positive := fun P => isEmptyElim P
           along := fun P => isEmptyElim P }⟩

theorem leafGeometry_iff_transitive [CompactSpace M] [ConnectedSpace M] (W : Plaques g) (hs : Subexp D) :
    Nonempty (LeafGeometry g d D) ↔ Transitive g := by
  refine ⟨fun ⟨l⟩ => ?_, leafGeometry_of_transitive W⟩
  exact W.brackets.transitive_or_repeller.resolve_right
    (fun ⟨P⟩ => (no_repeller l hs).false P)

variable [CompactSpace M] [ConnectedSpace M] [Nontrivial M] [MeasurableSpace M] [BorelSpace M]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] [FiniteDimensional ℝ E]
  {N : ℕ}

/-- This equivalence concerns the chosen iterate. Its reverse implication
does not build any actual chart or transport. -/
theorem measuredSlides_iff_transitive_power (C : Cocycle (⇑f) E)
    (A : PathAtlas (power f N)) (U : PathAtlas (power f N).symm)
    (hb : FixedScale A.toOrbitRates U.toOrbitRates) (h : C.Equation11) :
    Nonempty (MeasuredSlides C A U hb) ↔ Transitive (power f N) := by
  constructor
  · rintro ⟨I⟩
    exact (transitive_or_repeller_of_topologicalAnosov hb.topologicalAnosov).resolve_right
      (fun ⟨Q⟩ => (no_repeller_of_eq11 C (I.inputs C hb).geometry h).false Q)
  · intro ht
    have : IsEmpty (Repeller (power f N)) := no_repeller_of_transitive ht
    exact ⟨{ charts := fun Q => isEmptyElim Q
             r₀ := fun Q => isEmptyElim Q
             positive := fun Q => isEmptyElim Q
             along := fun Q => isEmptyElim Q }⟩

end OneSided
