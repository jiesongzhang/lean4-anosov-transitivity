module

public import OneSided.CutoffDisk
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-!
# Derivative and Lipschitz estimates for each inverse branch

Every branch is defined near the closure of its source piece. The strict
chain rule in the centered charts gives both its exact derivative and the
one-sided metric bound required for the transported maximum.
-/

@[expose] public section

open Metric Set Filter Topology Function
open scoped NNReal

namespace OneSided.SmoothDisk

variable {S Y : Type} [MetricSpace S] [MetricSpace Y] {x : S} {r : ℝ} {f : S → Y}

/-- One open injectivity region inside the disk. -/
structure Sheet (x : S) (r : ℝ) (f : S → Y) where
  e : OpenPartialHomeomorph S Y
  U : Set S
  isOpen : IsOpen U
  source : U ⊆ e.source
  disk : U ⊆ ball x r
  eq : EqOn e f U

namespace Sheet

variable (B : Sheet x r f)

theorem inside {u : S} (hu : u ∈ B.U) : u ∈ closedBall x r :=
  ball_subset_closedBall (B.disk hu)

theorem left {u : S} (hu : u ∈ B.U) : B.e.symm (f u) = u := by
  rw [← B.eq hu, B.e.left_inv (B.source hu)]

theorem inj : InjOn f B.U := by
  intro u hu v hv huv
  rw [← B.left hu, huv, B.left hv]

theorem inverse {u : S} (hu : u ∈ B.U) : Tendsto B.e.symm (𝓝 (f u)) (𝓝 u) := by
  rw [← B.eq hu]
  exact B.e.tendsto_symm (B.source hu)

theorem right {u : S} (hu : u ∈ B.U) : ∀ᶠ y in 𝓝 (f u), f (B.e.symm y) = y := by
  have h : f u ∈ B.e.target := by rw [← B.eq hu]; exact B.e.map_source (B.source hu)
  filter_upwards [B.e.eventually_right_inverse h,
    (B.inverse hu).eventually (B.isOpen.eventually_mem hu)] with y hy hU
  exact (B.eq hU).symm.trans hy

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {d : ℕ} (P : SmoothDisk d E x r f)

/-- A branch is subordinate to the fiberwise maximum on a neighborhood. -/
theorem below {u : S} (hu : u ∈ B.U) :
    ∀ᶠ y in 𝓝 (f u), P.χ (B.e.symm y) ≤ P.cutoff y := by
  filter_upwards [B.right hu, (B.inverse hu).eventually (B.isOpen.eventually_mem hu)]
    with y he hy
  exact (P.le_cutoff (B.inside hy)).trans_eq (congrArg P.cutoff he)

/-- Differentiate the local inverse in the charts at an arbitrary
point of the sheet, not just at the point defining the inverse. -/
theorem derivative {u : S} (hu : u ∈ B.U) :
    HasStrictFDerivAt ((P.χ ∘ B.e.symm) ∘ (P.dst (f u)).symm)
      ((P.grad u).comp (P.T u).symm.toContinuousLinearMap) 0 := by
  let s := P.src u
  let t := P.dst (f u)
  let g := s.symm ∘ B.e.symm ∘ t.symm
  have hs : 0 ∈ s.source := (P.source _ (B.inside hu)).1
  have hs₀ : s 0 = u := (P.source _ (B.inside hu)).2
  have ht : f u ∈ t.source := (P.target _).1
  have ht₀ : t (f u) = 0 := (P.target _).2
  have hst : u ∈ s.target := hs₀ ▸ s.map_source hs
  have htt : (0 : E) ∈ t.target := ht₀ ▸ t.map_source ht
  have ht' : Tendsto t.symm (𝓝 0) (𝓝 (f u)) := ht₀ ▸ t.tendsto_symm ht
  have hs' : Tendsto s.symm (𝓝 u) (𝓝 0) := hs₀ ▸ s.tendsto_symm hs
  have g₀ : g 0 = 0 := by
    have ht₁ : t.symm 0 = f u := ht₀ ▸ t.left_inv ht
    have hs₁ : s.symm u = 0 := hs₀ ▸ s.left_inv hs
    simp only [g,comp_apply,ht₁,B.left hu,hs₁]
  have hcont : ContinuousAt g 0 := by
    rw [ContinuousAt, g₀]
    exact hs'.comp ((B.inverse hu).comp ht')
  have hs_eq := ((B.inverse hu).comp ht').eventually (s.eventually_right_inverse hst)
  have hginv : ∀ᶠ z in 𝓝 (0 : E), (t ∘ f ∘ s) (g z) = z := by
    filter_upwards [hs_eq, ht'.eventually (B.right hu), t.eventually_right_inverse htt]
      with z h₁ h₂ h₃
    simp only [comp_apply] at h₁
    simp only [g,comp_apply,h₁,h₂,h₃]
  have hd : HasStrictFDerivAt (t ∘ f ∘ s) (P.T u).toContinuousLinearMap (g 0) := by
    rw [g₀]
    exact P.deriv _ (B.inside hu)
  have hg := HasStrictFDerivAt.of_local_left_inverse hcont hd hginv
  have hχ : HasStrictFDerivAt (P.χ ∘ s) (P.grad u) (g 0) := by
    rw [g₀]
    exact P.smooth _ (B.inside hu)
  apply (hχ.comp 0 hg).congr_of_eventuallyEq
  filter_upwards [hs_eq] with z hz
  exact congrArg P.χ hz

/-- The chart slope is the norm of the source derivative composed with
the actual inverse and the fixed identification of model spaces. -/
theorem branch_formula {u : S} (hu : u ∈ B.U) :
    HasFDerivAt ((P.χ ∘ B.e.symm) ∘ P.chart (f u))
      (((P.grad u).comp (P.T u).symm.toContinuousLinearMap).comp P.frame.toContinuousLinearMap) 0 := by
  have h := (B.derivative P hu).hasFDerivAt
  have he : P.frame.toContinuousLinearMap 0 = 0 := map_zero _
  exact (he.symm ▸ h : HasFDerivAt _ _ (P.frame.toContinuousLinearMap 0)).comp 0
    P.frame.toContinuousLinearMap.hasFDerivAt

theorem slope_bound {u : S} (hu : u ∈ B.U) :
    chartSlope P.chart (P.χ ∘ B.e.symm) (f u) ≤
      (3 * ‖P.frame.toContinuousLinearMap‖ / r) * ‖(P.T u).symm.toContinuousLinearMap‖ := by
  rw [chartSlope, (B.branch_formula P hu).fderiv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine (mul_le_mul_of_nonneg_right ((ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right (P.slope u (B.inside hu)) (norm_nonneg _))) (norm_nonneg _)).trans ?_
  exact le_of_eq (by ring)

/-- The target chart incurs at most `9/8`. The strict derivative gives
a local bound with constant `7L/2` in coordinates. -/
theorem local_bound {u : S} (hu : u ∈ B.U) {L : ℝ}
    (hL : 2 + ‖(P.T u).symm.toContinuousLinearMap‖ / r ≤ L) :
    ∃ U : Set Y, IsOpen U ∧ f u ∈ U ∧ (∀ y ∈ U, (P.χ ∘ B.e.symm) y ≤ P.cutoff y) ∧
      ∀ y ∈ U, ∀ z ∈ U, (P.χ ∘ B.e.symm) y - (P.χ ∘ B.e.symm) z ≤ 4 * L * dist y z := by
  have hp := div_nonneg (norm_nonneg (P.T u).symm.toContinuousLinearMap) P.radius.le
  have hLp : 0 < L := by linarith
  let K : ℝ≥0 := ⟨7 * L / 2, by positivity⟩
  have hk : ‖(P.grad u).comp (P.T u).symm.toContinuousLinearMap‖₊ < K := by
    apply NNReal.coe_lt_coe.mp
    change ‖_‖ < 7 * L / 2
    apply ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (P.slope u (B.inside hu)) (norm_nonneg _))).trans_lt
    rw [div_mul_eq_mul_div, mul_div_assoc]
    linarith
  obtain ⟨V,hV,hv⟩ := (B.derivative P hu).exists_lipschitzOnWith_of_nnNorm_lt K hk
  obtain ⟨W,hW,hw⟩ := P.metric (f u)
  let t := P.dst (f u)
  have ht : f u ∈ t.source := (P.target _).1
  have h₀ : t (f u) = 0 := (P.target _).2
  have ht' : t ⁻¹' V ∈ 𝓝 (f u) := (t.continuousAt ht).preimage_mem_nhds (h₀.symm ▸ hV)
  obtain ⟨U,hU,ho,hu'⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (inter_mem (inter_mem hW ht') (t.open_source.mem_nhds ht)) (B.below P hu))
  refine ⟨U,ho,hu',fun _ hy => (hU hy).2,fun y hy z hz => ?_⟩
  obtain ⟨⟨⟨hyW,hyV⟩,hyt⟩,_⟩ := hU hy
  obtain ⟨⟨⟨hzW,hzV⟩,hzt⟩,_⟩ := hU hz
  have h := hv.dist_le_mul _ hyV _ hzV
  change dist ((P.χ ∘ B.e.symm) (t.symm (t y))) ((P.χ ∘ B.e.symm) (t.symm (t z))) ≤
    (K : ℝ) * dist (t y) (t z) at h
  rw [t.left_inv hyt, t.left_inv hzt, Real.dist_eq] at h
  refine (le_abs_self _).trans (h.trans ((mul_le_mul_of_nonneg_left
    (hw.dist_le_mul _ hyW _ hzW) K.coe_nonneg).trans ?_))
  change 7 * L / 2 * (((9/8 : ℝ≥0) : ℝ) * dist y z) ≤ _
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ dist_nonneg
  norm_num
  linarith

end Sheet
end OneSided.SmoothDisk
