module

public import OneSided.AtlasTransitivity
public import OneSided.AtlasVolume
public import OneSided.TopologicalSource
public import OneSided.StablePartners

/-!
# Measured charts on the two intrinsic atlases

The charts live on the original system and its actual stable and unstable
classes. Ambient compatibility and the exponential ceiling follow from
the construction. Estimates on slides and prefix transports remain inputs.
-/

@[expose] public section

open Function Set MeasureTheory Metric
namespace OneSided

variable {M E : Type} [MetricSpace M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
  {f g : M ≃ₜ M} {N : ℕ}

namespace Cocycle

variable [Nonempty M] {F : M → M} (C : Cocycle F E)

theorem envelope_submul (n m : ℕ) :
    C.envelope (n + m) ≤ C.envelope n * C.envelope m := by
  obtain ⟨i, hi, x, he⟩ := C.attained (n + m)
  let j := min i n
  have hj : j ≤ n := min_le_right _ _
  have hk : i - j ≤ m := by unfold j; omega
  rw [he, ← Nat.add_sub_of_le (show j ≤ i from min_le_left _ _), segment_add]
  exact (distortion_trans _ _).trans
    (mul_le_mul (C.dist_le_envelope x hj) (C.dist_le_envelope _ hk)
      (zero_le_one.trans (distortion_ge_one _)) (zero_le_one.trans (C.envelope_lower n)))

/-- The exponential ceiling requires no one-step choice of frames. -/
theorem block_ceiling (N j : ℕ) {H : ℝ} (hH : C.envelope N ≤ H) :
    C.envelope (N*j) ≤ H ^ (2*j) := by
  have h1 := (C.envelope_lower N).trans hH
  induction j with
  | zero =>
    rw [Nat.mul_zero, Nat.mul_zero, pow_zero]
    obtain ⟨i,hi,x,he⟩ := C.attained 0
    rw [he, Nat.eq_zero_of_le_zero hi]
    change ‖ContinuousLinearMap.id ℝ E‖ * ‖ContinuousLinearMap.id ℝ E‖ ≤ _
    simp [ContinuousLinearMap.norm_id]
  | succ j ih =>
    rw [Nat.mul_succ, Nat.mul_succ 2, pow_add]
    exact (C.envelope_submul _ _).trans (mul_le_mul ih
      (hH.trans (by nlinarith)) (zero_le_one.trans (C.envelope_lower _))
        (pow_nonneg (zero_le_one.trans h1) _))

end Cocycle

variable [MeasurableSpace M] [BorelSpace M]

/-- A measured chart family before choosing the cocycle constants. -/
structure MeasuredCharts (A : PathAtlas g) (U : PathAtlas g.symm) (P : Repeller g) where
  α : Type
  patch : α → Patch
  small : ℕ → α → Prop
  ρ : ℝ
  radius_pos : 0 < ρ
  μ : Measure M
  volume : AtlasVolumeData A U P μ small (fun a => (patch a).covers ρ)
  H : ℝ
  K : ℝ
  ρ₀ : ℝ
  clearance_pos : 0 < ρ₀
  δ : ℕ → ℝ
  delta_pos : ∀ n, 0 < δ n
  tail : ℝ
  tail_pos : 0 < tail

variable [FiniteDimensional ℝ E] [ConnectedSpace M] [Nontrivial M] (C : Cocycle (⇑f) E)
  {A : PathAtlas (power f N)} {U : PathAtlas (power f N).symm}
  {P : Repeller (power f N)}
  (hb : FixedScale A.toOrbitRates U.toOrbitRates)

noncomputable def MeasuredCharts.toCharts (T : MeasuredCharts A U P) :
    Charts (Module.finrank ℝ E) (fun j => C.envelope (N*j)) where
  α := T.α
  patch := T.patch
  small := T.small
  ρ := T.ρ
  radius_pos := T.radius_pos
  volume := T.volume.toBackwardVolume hb.shadowing (A.partners U hb.shadowing)
  H := max T.H (C.envelope N)
  A := max 1 T.K
  H_ge := (C.envelope_lower _).trans (le_max_right _ _)
  A_ge := le_max_left _ _
  dim := Module.finrank_pos
  lower := fun j => C.envelope_lower (N*j)
  upper := fun j => C.block_ceiling N j (le_max_right _ _)
  ρ₀ := T.ρ₀
  clearance_pos := T.clearance_pos
  δ := T.δ
  delta_pos := T.delta_pos
  tail := T.tail
  tail_pos := T.tail_pos

theorem MeasuredCharts.same (T : MeasuredCharts A U P) :
    SameAmbient P (T.toCharts C hb) := by
  refine ⟨IsometryEquiv.refl M, fun _ => rfl, ?_, ?_⟩
  · exact image_id P.R
  · exact image_id P.V

/-- First-contact transports remain conditional on a proper repeller.
The charts and the two metric atlases refer to the same dynamics. -/
structure MeasuredSlides (C : Cocycle (⇑f) E) (A : PathAtlas (power f N))
    (U : PathAtlas (power f N).symm) (hb : FixedScale A.toOrbitRates U.toOrbitRates) where
  charts : ∀ Q : Repeller (power f N), MeasuredCharts A U Q
  r₀ : Repeller (power f N) → ℝ
  positive : ∀ Q, 0 < r₀ Q
  along : ∀ Q, ∀ y ∈ Q.basin, ∀ p ∈ Q.R, Asymptotic (power f N).symm y p →
    ∀ R ∈ Ioo (0 : ℝ) (r₀ Q),
      (∀ z ∈ ball (OrbitLeaf.center A y) R, z.pt ∈ Q.basin) →
      (∃ z : OrbitLeaf A y, dist z (OrbitLeaf.center A y) = R ∧ z.pt ∉ Q.basin) →
        Nonempty (Transport Q (A.plaques (A.paired U hb.shadowing))
          ((charts Q).toCharts C hb) y p R)

noncomputable def MeasuredSlides.inputs (I : MeasuredSlides C A U hb) :
    SlideInputs A (A.paired U hb.shadowing) (Module.finrank ℝ E) (fun j => C.envelope (N*j)) :=
  ⟨fun Q => (I.charts Q).toCharts C hb, fun Q => (I.charts Q).same C hb,
    I.r₀, I.positive, I.along⟩

/-- The topological alternative follows from fixed-scale intersections.
Measured charts and the subexponential bound exclude the proper source. -/
theorem transitive_of_measured_charts (I : MeasuredSlides C A U hb)
    (h : C.Equation11) : Transitive f := by
  apply of_iterate (N := N)
  exact (transitive_or_repeller_of_topologicalAnosov hb.topologicalAnosov).resolve_right
    (fun ⟨Q⟩ => (no_repeller_of_eq11 C (I.inputs C hb).geometry h).false Q)

/-- Both atlases may be built from local graph boxes. Neither a global
stable path metric nor shadowing has to be supplied by the application. -/
theorem transitive_of_measured_graphs (R : OrbitRates (power f N))
    (V : OrbitRates (power f N).symm) (S : LocalGraphBoxes (power f N) R.γ)
    (T : LocalGraphBoxes (power f N).symm V.γ) (hB : FixedScale R V)
    (I : MeasuredSlides C (R.ofGraphs S) (V.ofGraphs T) hB)
    (h : C.Equation11) : Transitive f :=
  transitive_of_measured_charts C hB I h

end OneSided
