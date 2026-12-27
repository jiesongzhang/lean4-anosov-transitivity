module

public import OneSided.IntrinsicBoxes

/-!
# Backward volumes from intrinsic path atlases

The forward and backward atlases can have different rates. Slide data only
control the unstable displacement at time zero and the Jacobian on short
tracks. Finiteness of all pullbacks follows from time-zero finiteness and
the inverse change of variables, even for sets not assumed measurable.
-/

@[expose] public section

open MeasureTheory Filter Set Function
open scoped Topology ENNReal

namespace OneSided

variable {M : Type} [MetricSpace M] {g : M ≃ₜ M}

namespace PathAtlas

/-- Stable balls viewed as subsets of the ambient space. -/
noncomputable abbrev disk (A : PathAtlas g) (x : M) (r : ℝ) : Set M :=
  leafBall (fun x y => Asymptotic g y x) A.leafDist x r

variable [CompactSpace M] (A : PathAtlas g)

theorem contract_at_rate {q : ℝ} (hq : A.θ ≤ q) (x y : M) (h : Asymptotic g y x) :
    Asymptotic g (g y) (g x) ∧ A.leafDist (g x) (g y) ≤ q * A.leafDist x y := by
  obtain ⟨h₁, h₂⟩ := A.leaf_contract x y h
  exact ⟨h₁, h₂.trans (mul_le_mul_of_nonneg_right hq (A.realizes h).nonneg)⟩

theorem iterate_dist_bound {q : ℝ} (hq : A.θ ≤ q) {x y : M} (h : Asymptotic g y x)
    (n : ℕ) : Asymptotic g (g^[n] y) (g^[n] x) ∧
      A.leafDist (g^[n] x) (g^[n] y) ≤ q ^ n * A.leafDist x y := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', pow_succ', mul_assoc]
    obtain ⟨h₁, h₂⟩ := A.contract_at_rate hq _ _ ih.1
    exact ⟨h₁, h₂.trans (mul_le_mul_of_nonneg_left ih.2 (A.nonneg.trans hq))⟩

end PathAtlas

variable [MeasurableSpace M]

/-- A slide with bounded unstable displacement. The local estimate on the
pullback Jacobians is stated in terms of the actual unstable distance. -/
def AtlasSlide (U : PathAtlas g.symm) (μ : Measure M) (s t : Set M) : Prop :=
  μ s ≠ ∞ ∧ ∃ (τ : M → M) (R : ℝ) (J : ℕ → M → ℝ≥0∞),
    t ⊆ τ '' s ∧
    (∀ x ∈ s, Asymptotic g.symm (τ x) x ∧ U.leafDist x (τ x) ≤ R) ∧
    (∀ n, BranchChange μ ((g^[n]) ⁻¹' s) ((g^[n]) ⁻¹' t) (J n)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ n x, x ∈ (g^[n]) ⁻¹' s →
      U.leafDist x (g.symm^[n] (τ (g^[n] x))) < δ → J n x ≤ ENNReal.ofReal (1 + ε)

/-- Disk, holonomy and volume inputs. All metric estimates on the leaves,
the local product boxes and the decay rate of the tracks will be derived. -/
structure AtlasVolumeData (A : PathAtlas g) (U : PathAtlas g.symm)
    (P : Repeller g) (μ : Measure M) {α : Type*} (Small : ℕ → α → Prop)
    (Covers : α → Prop) where
  source : α → Set M
  target : α → Set M
  ρ : ℝ
  ρ_pos : 0 < ρ
  covered : ∀ a, Covers a → ∃ z, A.disk z ρ ⊆ target a
  target_finite : ∀ a, μ (target a) ≠ ∞
  unit_finite : ∀ z, μ (A.disk z 1) ≠ ∞
  H : ℝ
  H_ge : 1 ≤ H
  invJac : M → ℝ≥0∞
  invJac_bound : ∀ x, invJac x ≤ ENNReal.ofReal H
  inverse_change : ∀ s, MeasurableSet s → μ (g ⁻¹' s) ≤ ∫⁻ x in s, invJac x ∂μ
  original : ∀ a, AtlasSlide U μ (source a) (target a)
  count : ℕ
  ref : Fin count → Set M
  ref_pos : ∀ i n, 0 < backwardMass g μ (ref i) n
  ref_finite : ∀ i, μ (ref i) ≠ ∞
  reference_boxes : ∀ i, ∃ (W : Set M) (η : ℝ), IsOpen W ∧ (W ∩ P.R).Nonempty ∧ 0 < η ∧
      ∀ r ∈ W, ∀ y, Asymptotic g.symm y r → U.leafDist r y < η →
        ∃ s ⊆ A.disk y 1, AtlasSlide U μ s (ref i)
  center : α → M
  source_scale : ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, ∀ a, Small k a →
      source a ⊆ A.disk (center a) δ
  projection_germ : ∀ z ∈ closure {x | ∃ a m, g.symm^[m] (center a) = x},
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ w in 𝓝 z, A.disk w δ ⊆ P.basin ∧
      ∀ a (m : ℕ), (g^[m]) ⁻¹' source a ⊆ A.disk w δ →
        ∃ i, ∃ s ⊆ ref i, AtlasSlide U μ s ((g^[m]) ⁻¹' source a)

namespace AtlasVolumeData

variable {A : PathAtlas g} {U : PathAtlas g.symm} {P : Repeller g} {μ : Measure M}
  {α : Type*} {Small : ℕ → α → Prop} {Covers : α → Prop}
  (D : AtlasVolumeData A U P μ Small Covers)

include D in
/-- Measurable envelopes allow the finiteness argument to apply to arbitrary disks. -/
theorem pullback_finite {s : Set M} (hs : μ s ≠ ∞) (n : ℕ) :
    μ ((g^[n]) ⁻¹' s) ≠ ∞ := by
  induction n with
  | zero => exact hs
  | succ n ih =>
    rw [iterate_succ, preimage_comp]
    let t := (g^[n]) ⁻¹' s
    have ht : μ (toMeasurable μ t) ≠ ∞ := by rwa [measure_toMeasurable]
    apply ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := D.H)) ht)
    apply (measure_mono (preimage_mono (subset_toMeasurable μ t))).trans
    apply (D.inverse_change _ (measurableSet_toMeasurable μ t)).trans
    exact (setLIntegral_mono (g := fun _ => ENNReal.ofReal D.H) measurable_const
      (fun x _ => D.invJac_bound x)).trans_eq (setLIntegral_const _ _)

variable [CompactSpace M] [BorelSpace M]

/-- Assemble the abstract backward-volume argument using the intrinsic
distances of the two atlases. No compatibility between the two rates is needed. -/
noncomputable def toBackwardVolume (hs : Dynamics.HasTwoSidedShadowing g)
    (h : ∀ x : M, ∃ y, Asymptotic g y x ∧ y ≠ x) : BackwardVolume α Small Covers where
  M := M
  g := g
  P := P
  measurable := g.continuous.measurable
  μ := μ
  leaf := fun x y => Asymptotic g y x
  d := A.leafDist
  trans := A.trans
  triangle := A.triangle
  radial := A.radial_of_nontrivial hs h
  θ := max A.θ U.θ
  θ_nonneg := A.nonneg.trans (le_max_left _ _)
  θ_lt := max_lt A.lt U.lt
  contract := A.contract_at_rate (le_max_left _ _)
  source := D.source
  target := D.target
  ρ := D.ρ
  ρ_pos := D.ρ_pos
  covered := D.covered
  target_finite := fun a => D.pullback_finite (D.target_finite a)
  unit_meas := fun z => A.measurableSet_leafBall z 1
  unit_finite := fun z => D.pullback_finite (D.unit_finite z)
  H := D.H
  H_ge := D.H_ge
  invJac := D.invJac
  invJac_bound := D.invJac_bound
  inverse_change := fun z n => D.inverse_change _
    ((A.measurableSet_leafBall z 1).preimage (g.continuous.iterate n).measurable)
  slide := AtlasSlide U μ
  original := D.original
  germs := by
    rintro s t ⟨hfinite, τ, R, J, -, ht, hcv, hJ⟩
    refine ⟨J, fun n x => U.leafDist x (g.symm^[n] (τ (g^[n] x))), R,
      D.pullback_finite hfinite, hcv, ?_, hJ⟩
    intro n x hx
    obtain ⟨h₁, h₂⟩ := ht (g^[n] x) hx
    have hb := (U.iterate_dist_bound (le_max_right A.θ U.θ) h₁ n).2.trans
      (mul_le_mul_of_nonneg_left h₂ (pow_nonneg (U.nonneg.trans (le_max_right _ _)) n))
    rwa [(show LeftInverse (⇑g.symm) (⇑g) from g.left_inv).iterate n x] at hb
  count := D.count
  ref := D.ref
  ref_pos := D.ref_pos
  ref_finite := fun i => D.pullback_finite (D.ref_finite i)
  unstable := fun x y => Asymptotic g.symm y x
  du := U.leafDist
  ucontract := U.contract_at_rate (le_max_right _ _)
  ambient_dist := U.ambient_dist
  tracks := by
    intro a y hy
    obtain ⟨-, τ, _R, _J, hcov, ht, -⟩ := D.original a
    obtain ⟨x, hx, rfl⟩ := hcov hy
    exact ⟨x, hx, (ht x hx).1⟩
  boxes := A.boxes U hs
  reference_boxes := D.reference_boxes
  K₁ := closure {x | ∃ a m, g.symm^[m] (D.center a) = x}
  compact₁ := isClosed_closure.isCompact
  center := D.center
  center_mem := fun a m => subset_closure ⟨a, m, rfl⟩
  source_scale := D.source_scale
  invLip := A.H
  invLip_pos := zero_lt_one.trans_le A.H_ge
  inverse_lip := A.inverse_lip
  projection_germ := D.projection_germ

include D in
/-- The forbidden scale for locally controlled slides on a pair of atlases. -/
theorem forbidden (hs : Dynamics.HasTwoSidedShadowing g)
    (h : ∀ x : M, ∃ y, Asymptotic g y x ∧ y ≠ x) :
    ∃ k : ℕ, ∀ a : α, Small k a → ¬ Covers a :=
  (D.toBackwardVolume hs h).forbidden

end AtlasVolumeData

end OneSided
