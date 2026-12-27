module

public import OneSided.RealPlaques
public import OneSided.Canonical
public import OneSided.Direct

/-!
# Transitivity with stable plaques constructed from orbit data

The metric construction and the local product theorem apply to every base
point, independently of any repeller or cocycle. The remaining transport
hypotheses are conditional on a proper repeller. They still need an
independent smooth realization.
-/

@[expose] public section

open Set Metric Function
namespace OneSided

variable {M : Type} [MetricSpace M] {g f : M ≃ₜ M} {N d : ℕ} {D : ℕ → ℝ}

/-- An ambient inverse contraction rate, with no distortion condition. -/
structure BackwardRate (g : M ≃ₜ M) (γ : ℝ) where
  τ : ℝ
  nonneg : 0 ≤ τ
  lt : τ < 1
  bound : ∀ y w, w ∈ orbitCore g.symm γ y → ∀ n : ℕ,
    dist (g.symm^[n] w) (g.symm^[n] y) ≤ τ ^ n * dist w y

/-- Restrict the inverse estimate to a common orbit radius. -/
def BackwardRate.restrict (U : OrbitRates g.symm) {γ : ℝ} (h : γ ≤ U.γ) :
    BackwardRate g γ where
  τ := U.θ
  nonneg := U.nonneg
  lt := U.lt
  bound := fun y w hw => U.contract y w y (fun n => (hw n).trans h)
    (fun n => by rw [dist_self]; exact U.radius_pos.le)

/-- PaperLib supplies the fixed-scale intersections from two-sided shadowing. -/
noncomputable def OrbitRates.intersections (R : OrbitRates g)
    (hs : Dynamics.HasTwoSidedShadowing g) (U : BackwardRate g R.γ) :
    CoreIntersections g R.γ := by
  let a := bracket_of_shadowing hs R.radius_pos
  exact ⟨R.γ,le_rfl,a.choose,U.τ,a.choose_spec.1,U.nonneg,U.lt,a.choose_spec.2,U.bound⟩

/-- Two possibly different orbit radii suffice. -/
noncomputable def PathAtlas.paired (A : PathAtlas g) (U : PathAtlas g.symm)
    (hs : Dynamics.HasTwoSidedShadowing g) : CoreIntersections g A.γ := by
  let a := bracket_of_shadowing hs (lt_min A.radius_pos U.radius_pos)
  let V : BackwardRate g (min A.γ U.γ) := BackwardRate.restrict U.toOrbitRates (min_le_right _ _)
  exact ⟨_,min_le_left _ _,a.choose,V.τ,a.choose_spec.1,V.nonneg,V.lt,a.choose_spec.2,V.bound⟩

variable [CompactSpace M]

/-- Construct genuine stable carriers and local product without assuming
any abstract plaque field, volume, cocycle, or transport data. -/
theorem graph_plaques (R : OrbitRates g) (graphs : LocalGraphBoxes g R.γ)
    (hs : Dynamics.HasTwoSidedShadowing g) (U : BackwardRate g R.γ) :
    ∃ W : Plaques g, (∀ x, range (W.incl x) = Dynamics.stableSet g x) ∧
      LocalProduct g W.S W.o W.incl := by
  let A := R.ofGraphs graphs
  let B := R.intersections hs U
  refine ⟨A.plaques B, fun x => ?_, A.local_product B⟩
  rw [A.range_eq B x]
  exact Set.ext fun y => (mem_stableSet_iff_asymptotic g x y).symm

/-- The outstanding inputs are measured charts and local transports
at first contact on the *constructed* leaves. No plaques are supplied. -/
structure SlideInputs (A : PathAtlas g) (B : CoreIntersections g A.γ) (d : ℕ) (D : ℕ → ℝ) where
  charts : Repeller g → Charts d D
  compatible : ∀ P, SameAmbient P (charts P)
  r₀ : Repeller g → ℝ
  positive : ∀ P, 0 < r₀ P
  along : ∀ P, ∀ y ∈ P.basin, ∀ p ∈ P.R, Asymptotic g.symm y p →
    ∀ R ∈ Ioo (0 : ℝ) (r₀ P),
      (∀ z ∈ ball (OrbitLeaf.center A y) R, z.pt ∈ P.basin) →
      (∃ z : OrbitLeaf A y, dist z (OrbitLeaf.center A y) = R ∧ z.pt ∉ P.basin) →
        Nonempty (Transport P (A.plaques B) (charts P) y p R)

noncomputable def SlideInputs.geometry {A : PathAtlas g} {B : CoreIntersections g A.γ}
    (I : SlideInputs A B d D) : LeafGeometry g d D :=
  ⟨A.plaques B, I.charts, I.compatible, I.r₀, I.positive, I.along⟩

variable [ConnectedSpace M] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (C : Cocycle (⇑f) E)

/-- A single-scale bracket suffices when available directly. -/
theorem transitive_of_orbit_charts (A : PathAtlas (power f N))
    (B : CoreIntersections (power f N) A.γ)
    (I : SlideInputs A B (Module.finrank ℝ E) (fun j => C.envelope (N*j)))
    (h : C.Equation11) : Transitive f :=
  transitive_of_zero_rate C I.geometry h

/-- The graph version uses shadowing to construct the bracket. -/
theorem transitive_of_graphs (R : OrbitRates (power f N))
    (graphs : LocalGraphBoxes (power f N) R.γ)
    (hs : Dynamics.HasTwoSidedShadowing (power f N)) (U : BackwardRate (power f N) R.γ)
    (I : SlideInputs (R.ofGraphs graphs) (R.intersections hs U)
      (Module.finrank ℝ E) (fun j => C.envelope (N*j)))
    (h : C.Equation11) : Transitive f :=
  transitive_of_orbit_charts C _ _ I h

/-- Version without a global trivialization of the cocycle. -/
theorem transitive_of_fiber_charts {V : M → Type} [∀ x, NormedAddCommGroup (V x)]
    [∀ x, NormedSpace ℝ (V x)] (F : FiberCocycle (⇑f) V)
    (A : PathAtlas (power f N)) (B : CoreIntersections (power f N) A.γ)
    (I : SlideInputs A B d (fun j => F.envelope (N*j))) (h : F.Equation11) :
    Transitive f :=
  transitive_of_intrinsic_zero_rate F I.geometry h

end OneSided
