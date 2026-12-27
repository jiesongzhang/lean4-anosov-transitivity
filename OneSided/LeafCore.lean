module

public import OneSided.Exclusion

/-!
# Exclusion from leaf geometry and subexponential growth

The geometric hypotheses can be given on a large fixed iterate.
The distortion envelope is sampled at multiples of this iterate.
The geometric realization of these inputs for a smooth Anosov map is a
separate obligation.
-/

@[expose] public section

open Set Function Metric

namespace OneSided

variable {M : Type} [MetricSpace M] {d : ℕ} {D : ℕ → ℝ}
  {f g : M ≃ₜ M}

/-- A natural iterate represented as a homeomorphism. -/
def power (f : M ≃ₜ M) (N : ℕ) : M ≃ₜ M where
  toFun := f^[N]
  invFun := f.symm^[N]
  left_inv := (show LeftInverse (⇑f.symm) (⇑f) from f.left_inv).iterate N
  right_inv := (show LeftInverse (⇑f) (⇑f.symm) from f.right_inv).iterate N
  continuous_toFun := f.continuous.iterate N
  continuous_invFun := f.symm.continuous.iterate N

/-- Compatibility of the measured copy of the ambient space with the given
dynamics. In the intended application the identification is the identity. -/
def SameAmbient (P : Repeller g) (G : Charts d D) : Prop :=
  letI := G.volume.metric
  ∃ e : G.volume.M ≃ᵢ M, Semiconj e G.volume.g g ∧ e '' G.volume.P.R = P.R ∧
    e '' G.volume.P.V = P.V

/-- Local geometric hypotheses. For a proper basic repeller one works in
its inverse basin. The radius used below is the first contact radius with
the complement of that basin. The output of 'along' provides local boxes
and admissible prefixes, starting at time zero. It does not give a slide
of the full disk along the whole path. -/
structure LeafGeometry (g : M ≃ₜ M) (d : ℕ) (D : ℕ → ℝ) where
  W : Plaques g
  charts : Repeller g → Charts d D
  compatible : ∀ P, SameAmbient P (charts P)
  r₀ : Repeller g → ℝ
  positive : ∀ P, 0 < r₀ P
  along : ∀ P, ∀ y ∈ P.basin, ∀ p ∈ P.R, Asymptotic g.symm y p →
    ∀ R ∈ Ioo (0 : ℝ) (r₀ P),
      (∀ z ∈ ball (W.o y) R, W.incl y z ∈ P.basin) →
      (∃ z, dist z (W.o y) = R ∧ W.incl y z ∉ P.basin) →
        Nonempty (Transport P W (charts P) y p R)

variable [CompactSpace M] [PreconnectedSpace M]

/-- The central geometric conclusion is independent of the spectral
decomposition. In particular no mixing input is used in this theorem. -/
theorem no_repeller (geometry : LeafGeometry g d D) (hs : Subexp D) :
    IsEmpty (Repeller g) := by
  constructor
  intro P
  obtain ⟨y, hy, ⟨e⟩⟩ := P.edge geometry.W (geometry.positive P)
  obtain ⟨p, hp, hyp⟩ := P.access geometry.W hy
  obtain ⟨F⟩ := geometry.along P y hy p hp hyp _ ⟨e.pos, e.small⟩
    (fun z hz => e.inside z (mem_ball.mp hz)) ⟨e.z, rfl, e.outside⟩
  exact e.exclude hp F hs

end OneSided
