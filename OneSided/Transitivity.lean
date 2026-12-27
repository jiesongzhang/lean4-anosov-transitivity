module

public import OneSided.Exclusion
public import OneSided.Spectral
public import OneSided.Cocycle

/-!
# One-sided transitivity under explicit geometric inputs

The topological conclusions are about the original map. Only the geometric
hypotheses and the spectral decomposition use a large iterate. The operator
cocycle, its periodic returns, and its distortion envelope all refer to f.
The geometric realization of these inputs for a smooth Anosov map is a
separate obligation.
-/

@[expose] public section

open Set Function Metric

namespace OneSided

variable {M : Type} [MetricSpace M] {d : ℕ} {D : ℕ → ℝ}
  {f g : M ≃ₜ M}

/-- A positive iterate represented as a homeomorphism. -/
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

theorem transitive_of_subexp (s : Spectral g) (geometry : LeafGeometry g d D)
    (hs : Subexp D) : Transitive g := by
  rcases s.alternative with h | ⟨⟨P⟩⟩
  · exact h
  · exact ((no_repeller geometry hs).false P).elim

theorem mixing_of_subexp (s : Spectral g) (geometry : LeafGeometry g d D)
    (hs : Subexp D) : Mixing g :=
  s.mixing (no_repeller geometry hs)

/-- Apply the assertion only to the selected iterate, then recover the
open-set hitting property for f. -/
theorem transitive_of_iterated_data (f : M ≃ₜ M) (N : ℕ) (s : Spectral (power f N))
    (geometry : LeafGeometry (power f N) d (fun j => D (N * j))) (hs : Subexp D) :
    Transitive f :=
  of_iterate (N := N) (transitive_of_subexp s geometry (hs.iterate N))

theorem mixing_of_iterated_data (f : M ≃ₜ M) {N : ℕ} (hN : 0 < N)
    (s : Spectral (power f N))
    (geometry : LeafGeometry (power f N) d (fun j => D (N * j))) (hs : Subexp D) :
    Mixing f :=
  mixing_of_iterate hN (mixing_of_subexp s geometry (hs.iterate N))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
  [Nonempty M] (C : Cocycle (⇑f) E)

/-- Periodic-rate version with the identification of the return exponents
stated in the spectrum input. Rates of different orbits may be unrelated. -/
theorem transitive_of_one_rate (rates : C.Spectrum)
    (hp : ∀ x : M, ∀ k : ℕ, 0 < k → IsPeriodicPt (⇑f) k x → rates.lo x k = rates.hi x k)
    (N : ℕ) (s : Spectral (power f N))
    (geometry : LeafGeometry (power f N) d (fun j => C.envelope (N * j))) :
    Transitive f :=
  transitive_of_iterated_data f N s geometry (rates.criterion.mp hp)

theorem mixing_of_one_rate (rates : C.Spectrum)
    (hp : ∀ x : M, ∀ k : ℕ, 0 < k → IsPeriodicPt (⇑f) k x → rates.lo x k = rates.hi x k)
    {N : ℕ} (hN : 0 < N) (s : Spectral (power f N))
    (geometry : LeafGeometry (power f N) d (fun j => C.envelope (N * j))) :
    Mixing f :=
  mixing_of_iterated_data f hN s geometry (rates.criterion.mp hp)

end OneSided
