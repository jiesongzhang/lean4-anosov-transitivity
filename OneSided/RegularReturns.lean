module

public import OneSided.Closing
public import OneSided.Cone
public import OneSided.Detection
public import Mathlib.Dynamics.Ergodic.Conservative

/-!
# From a positive-measure block to a periodic witness

Poincaré recurrence is applied to the intersections of the block with a
countable basis. This gives simultaneous return to the block and the desired
small ambient ball, after an arbitrary minimum time. The cone hypothesis is
a finite-segment statement on the block. The alternative in
`FromSplitting` only needs cone estimates along periodic tracking orbits.
-/

@[expose] public section

namespace OneSided

open Function Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology

variable {M : Type} [MetricSpace M] {g : M → M}

/-- An arbitrarily late near return with both endpoints in a given block. -/
theorem near_return [SecondCountableTopology M] [MeasurableSpace M] [OpensMeasurableSpace M]
    {μ : Measure M} [IsFiniteMeasure μ] (h : MeasurePreserving g μ μ)
    {K : Set M} (hm : MeasurableSet K) (hK : μ K ≠ 0) (N : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ x ∈ K, ∃ n : ℕ, 0 < n ∧ N ≤ n ∧ g^[n] x ∈ K ∧ dist (g^[n] x) x < δ := by
  have hbase : ∀ᵐ x ∂μ, ∀ U ∈ countableBasis M, x ∈ K ∩ U →
      ∃ᶠ n : ℕ in atTop, g^[n] x ∈ K ∩ U :=
    (ae_ball_iff (countable_countableBasis M)).2 fun _ hU =>
      h.conservative.ae_mem_imp_frequently_image_mem
        (hm.inter (isOpen_of_mem_countableBasis hU).measurableSet).nullMeasurableSet
  obtain ⟨x,hx,hxu⟩ := ((frequently_ae_mem_iff.2 hK).and_eventually hbase).exists
  obtain ⟨U,hU,hux,hu⟩ := (isBasis_countableBasis M).mem_nhds_iff.mp (ball_mem_nhds x hd)
  obtain ⟨n,⟨hnk,hnu⟩,hn,hN⟩ := ((hxu U hU ⟨hx,hux⟩).and_eventually
    ((eventually_gt_atTop 0).and (eventually_ge_atTop N))).exists
  exact ⟨x,hx,n,hn,hN,hnk,mem_ball.mp (hu hnu)⟩

/-- Exponential tracking with an adjustable coefficient at the two ends. -/
def ExponentialClosing (g : M → M) (τ : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
    ∀ n : ℕ, 0 < n → ∀ x, dist (g^[n] x) x < δ →
      ∃ p, IsPeriodicPt g n p ∧ ∀ i ≤ n, dist (g^[i] x) (g^[i] p) ≤ η * τ ^ min i (n - i)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Cocycle

variable (C : Cocycle g E)

/-- Positive ergodic gaps give a positive-measure set where sufficiently
long, close returns admit a finite cone test along any exponentially close
orbit segment. The comparison segment need not be periodic. -/
def ConeBlocks (τ : ℝ) : Prop :=
  letI := borel M
  ∀ ν : ProbabilityMeasure M, Ergodic g ν → ∀ a : ℝ, 0 < a →
    (∀ᵐ y ∂(ν : Measure M), HasGap C.logDist y a) →
    ∃ (K : Set M) (N : ℕ) (η r : ℝ), MeasurableSet K ∧ (ν : Measure M) K ≠ 0 ∧
      0 < η ∧ 0 < r ∧ ∀ x ∈ K, ∀ n : ℕ, N ≤ n → g^[n] x ∈ K →
      dist (g^[n] x) x < r → ∀ p, (∀ i ≤ n, dist (g^[i] x) (g^[i] p) ≤
        η * τ ^ min i (n - i)) → ConeChain g C.step p n

variable [CompactSpace M] [Nontrivial E]

theorem detection_of_coneBlocks {τ : ℝ} (closing : ExponentialClosing g τ)
    (blocks : C.ConeBlocks τ) : DetectsPositiveGaps g C.logDist := by
  let := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro ν hν a ha hy
  obtain ⟨K,N,η,r,hm,hK,hη,hr,hb⟩ := blocks ν hν a ha hy
  obtain ⟨δ,hd,hclose⟩ := closing η hη
  obtain ⟨x,hx,n,hn,hN,hf,hdx⟩ :=
    near_return hν.toMeasurePreserving hm hK N (lt_min hd hr)
  obtain ⟨p,hp,htrack⟩ := hclose n hn x (lt_min_iff.mp hdx).1
  have hc := hb x hx n hN hf (lt_min_iff.mp hdx).2 p htrack
  exact ⟨p,n,_,hn,hp,C.return_formula p n hp,C.ExpandingCone_positive hn hp hc.expandingCone⟩

end Cocycle

variable [CompactSpace M] [Nontrivial E] {f : M ≃ₜ M} (C : Cocycle (⇑f) E)
  {γ ε τ : ℝ}

/-- The orbit hypotheses and the finite cone test concern the original
map, even if geometric continuation uses a larger iterate. -/
theorem Cocycle.detection_of_shadowing (H : ContractingCores f γ ε τ)
    (h : CyclicShadowing f) (hb : C.ConeBlocks τ) : DetectsPositiveGaps f C.logDist :=
  C.detection_of_coneBlocks (H.exponential_closing h) hb

variable [ConnectedSpace M]

theorem mixing_of_coneBlocks (H : ContractingCores f γ ε τ) (h : CyclicShadowing f)
    (hb : C.ConeBlocks τ) (geometry : GeometricInputs C) (periodic : C.leastPeriodModuli) :
    Mixing f :=
  mixing_of_detection C (C.detection_of_shadowing H h hb) geometry periodic

theorem transitive_of_coneBlocks (H : ContractingCores f γ ε τ) (h : CyclicShadowing f)
    (hb : C.ConeBlocks τ) (geometry : GeometricInputs C) (periodic : C.leastPeriodModuli) :
    Transitive f :=
  (mixing_of_coneBlocks C H h hb geometry periodic).transitive

end OneSided
