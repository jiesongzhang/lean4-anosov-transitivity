module

public import OneSided.CutoffEnergy
public import OneSided.LocalVolume

/-!
# From one smooth disk to a transported patch

The disk map, the coordinates used to take its derivative and the image
sets are fixed before any upper bounds are chosen. Source volume costs
are calculated on the original disk. Target doubling and the single
mean inequality refer to the actual fiberwise maximum.
-/

@[expose] public section

open Metric Set Topology MeasureTheory
open scoped NNReal ENNReal

namespace OneSided

variable {S Y : Type} [MetricSpace S] [MetricSpace Y]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] {d : ℕ} {x : S} {r : ℝ} {f : S → Y} {C K L ρ : ℝ}

theorem EnergyData.enlarge {s t : Set Y} {B : ℝ}
    (h : EnergyData d B K L ρ s t) (hb : B ≤ C) : EnergyData d C K L ρ s t := by
  refine ⟨h.connected, h.segments, h.scale, h.distortion, ?_⟩
  let := borel Y
  obtain ⟨v,ν,μ,A,M,D,Λ,hC,rest⟩ := h.analysis
  exact ⟨v,ν,μ,A,M,D,Λ,hC.trans hb,rest⟩

namespace SmoothDisk

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace S] [BorelSpace S]
  [MeasurableSpace Y] [BorelSpace Y] (P : SmoothDisk d E x r f)

/-- Use the open ball of twice the radius to cover the closed disk,
without a condition on the measure of its boundary. -/
noncomputable def volumeCost (vol : Measure E) (b L : ℝ≥0) (d : ℕ) : ℝ :=
  (b : ℝ) * vol.real (ball 0 1) * (2 * (L : ℝ)) ^ d * 2 ^ d

include P in
omit [Nontrivial E] [MeasurableSpace Y] [BorelSpace Y] in
theorem disk_volume {σ : Measure S} {vol : Measure E} [vol.IsAddHaarMeasure]
    {m L a b : ℝ≥0} (h : LeafVolumeCharts σ vol ρ m L a b) (hr : r ≤ 2 * ρ) :
    σ (closedBall x r) ≤ ENNReal.ofReal (volumeCost vol b L d * r ^ d) := by
  have ht := P.radius
  have h₂ : 0 < 2 * r := by positivity
  have hu : 2 * r ≤ 4 * ρ := by linarith
  apply (measure_mono (closedBall_subset_ball (x := x) (show r < 2 * r by linarith))).trans
  rw [← ENNReal.ofReal_toReal (h.finite x h₂ hu)]
  apply ENNReal.ofReal_le_ofReal
  apply (h.upper x h₂ hu).trans
  rw [P.dim, mul_pow (2 : ℝ) r, volumeCost, mul_assoc _ (2 ^ d)]

/-- Local, scale-dependent inputs for one disk. The area formula on
injective restrictions is independent of K and L. The weak mean
inequality may use Lipschitz regularity of the transported cutoff. -/
structure Estimates (ρ C : ℝ) where
  σ : Measure S
  ν : Measure Y
  vol : Measure E
  [haar : vol.IsAddHaarMeasure]
  sourceSeg : HasSegments S
  targetSeg : HasSegments Y
  srcρ : ℝ
  sm : ℝ≥0
  sL : ℝ≥0
  sa : ℝ≥0
  sb : ℝ≥0
  source : LeafVolumeCharts σ vol srcρ sm sL sa sb
  small : r ≤ 2 * srcρ
  m : ℝ≥0
  ℓ : ℝ≥0
  a : ℝ≥0
  b : ℝ≥0
  radius : 0 < ρ
  scale : ρ ≤ 1 / 16
  target : LeafVolumeCharts ν vol ρ m ℓ a b
  measurable : Measurable fun u : closedBall x r => P.branchNorm u.val
  area : P.AreaFormula σ ν
  A : ℝ
  Λ : ℝ
  nonneg : 0 ≤ A
  dilation : 1 ≤ Λ
  mean : IsFiniteMeasure (P.energy ν) → (∃ c : ℝ≥0, LipschitzWith c P.cutoff) →
    ∀ y t, 0 < t → t ≤ 2 * ρ →
      (∫ z in ball y t, |P.cutoff z - (⨍ w in ball y t, P.cutoff w ∂ν)| ∂ν) ≤
        ν.real (ball y t) * (A * ((P.energy ν).real (ball y (Λ * t)))^((d : ℝ)⁻¹))
  constant : chartEnergyConstant d m ℓ a b A (P.budget (volumeCost vol sb sL d)) Λ ρ ≤ C

variable [ProperSpace S] [ProperSpace Y]

/-- The derivative bounds are allowed to vary. In particular no
derivative maximizing distortion is needed. -/
theorem energyData (h : P.Estimates ρ C)
    (hK : ∀ u ∈ closedBall x r, distortion (P.T u) ≤ K)
    (hL : ∀ u ∈ closedBall x r, 2 + ‖(P.T u).symm.toContinuousLinearMap‖ / r ≤ L) :
    EnergyData d C K L ρ (f '' closedBall x (r/2)) (f '' closedBall x r) := by
  have hx : x ∈ closedBall x r := mem_closedBall_self P.radius.le
  have hk := zero_le_one.trans ((distortion_ge_one _).trans (hK x hx))
  have hl : 1 ≤ L := by
    apply le_trans _ (hL x hx)
    exact (show (1 : ℝ) ≤ 2 by norm_num).trans
      (le_add_of_nonneg_right (div_nonneg (norm_nonneg _) P.radius.le))
  have hc := (h.sourceSeg.preconnected x (r/2)).image f
    (P.cont.mono (closedBall_subset_closedBall (half_le_self P.radius.le)))
  let := h.haar
  have hw : 0 ≤ volumeCost h.vol h.sb h.sL d := by unfold volumeCost; positivity
  have cut := P.transport h.measurable h.area hw (P.disk_volume h.source h.small) hK hL
  have hlip : LipschitzWith ⟨4 * L, by linarith⟩ P.cutoff := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    have ht := cut.lip h.targetSeg (zero_le_one.trans hl)
    rw [Real.dist_eq]
    exact abs_sub_le_iff.mpr ⟨ht u v, by rw [dist_comm]; exact ht v u⟩
  exact (EnergyData.of_charts hc h.targetSeg hk hl h.radius h.scale P.dim h.target
    P.core P.outside cut h.nonneg h.dilation (h.mean (cut.total hk).1 ⟨_,hlip⟩)).enlarge h.constant

section Patch

variable {D : ℕ → ℝ} {G : Charts d D} {n j k : ℕ} {a : G.α}
  [MeasurableSpace (G.patch a).Y] [BorelSpace (G.patch a).Y] [ProperSpace (G.patch a).Y]
  {F : S → Y} {g : S → (G.patch a).Y}

/-- The analytic field of the patch follows from the strict derivative
in the very charts used in the orbit factorization, by uniqueness. -/
noncomputable def toPatchData (Q : SmoothDisk d E x r g) (h : Q.Estimates G.ρ G.A)
    (small : G.small n a)
    (core : (G.patch a).core = g '' closedBall x (r / 2))
    (full : (G.patch a).full = g '' closedBall x r)
    (contract : ∀ w ∈ closedBall x (r / 2), dist (F w) (F x) ≤ dist (g w) (g x))
    (backward holonomy forward : S → E ≃L[ℝ] E)
    (factors : ∀ w ∈ closedBall x r, ∃ u v z : E → E,
      HasFDerivAt u (backward w).toContinuousLinearMap 0 ∧
      HasFDerivAt v (holonomy w).toContinuousLinearMap (u 0) ∧
      HasFDerivAt z (forward w).toContinuousLinearMap (v (u 0)) ∧
      (Q.dst (g w) ∘ g ∘ Q.src w) =ᶠ[𝓝 0] z ∘ v ∘ u)
    (bounds : ∀ w ∈ closedBall x r,
      distortion (backward w) ≤ D j ∧ distortion (holonomy w) ≤ G.A ∧
      distortion (forward w) ≤ D j ∧
      ‖(backward w).symm.toContinuousLinearMap‖ ≤ G.H ^ j ∧
      ‖(holonomy w).symm.toContinuousLinearMap‖ ≤ G.A ∧
      ‖(forward w).symm.toContinuousLinearMap‖ ≤ G.H ^ (j - k)) :
    G.PatchData n j k F x r where
  a := a
  small := small
  targetMap := g
  core := by rw [core]; exact mapsTo_image _ _
  full := by rw [full]; exact mapsTo_image _ _
  contract := contract
  E := E
  dimension := Q.dim
  sourceChart := Q.src
  targetChart := fun w => Q.dst (g w)
  centered := fun w hw => ⟨(Q.source w hw).1, (Q.source w hw).2, Q.target (g w)⟩
  backward := backward
  holonomy := holonomy
  forward := forward
  factors := factors
  bounds := bounds
  energy := by
    intro K L hT
    have hb (w : S) (hw : w ∈ closedBall x r) :
        distortion (Q.T w) ≤ K ∧ 2 + ‖(Q.T w).symm.toContinuousLinearMap‖ / r ≤ L := by
      obtain ⟨T,hd,hk,hl⟩ := hT w hw
      have he : Q.T w = T := by
        ext v
        exact DFunLike.congr_fun ((Q.deriv w hw).hasFDerivAt.unique hd) v
      rw [he]
      exact ⟨hk,hl⟩
    rw [core,full]
    exact Q.energyData h (fun w hw => (hb w hw).1) (fun w hw => (hb w hw).2)

end Patch
end SmoothDisk
end OneSided
