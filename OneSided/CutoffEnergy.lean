module

public import OneSided.CutoffPartition
public import OneSided.SingularWitness

/-!
# The critical energy of the transported maximum

Each term is integrated with the measure of its own source piece. The
determinant, the reciprocal of the smallest singular value and all
intermediate singular values come from the very same derivative.
Changing the number of sheets has no effect on the source budget.
-/

@[expose] public section

open Metric Set Filter Topology Function MeasureTheory
open scoped NNReal ENNReal

namespace OneSided.SmoothDisk

variable {S Y : Type} [MetricSpace S] [MetricSpace Y]
  [MeasurableSpace S] [MeasurableSpace Y]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] {d : ℕ} {x : S} {r : ℝ} {f : S → Y} (P : SmoothDisk d E x r f)
  {σ : Measure S} {ν : Measure Y} {K L W : ℝ}

/-- Only an area formula on injective restrictions, before applying any
distortion bound. The weight is evaluated on the target. -/
def AreaFormula (σ : Measure S) (ν : Measure Y) : Prop :=
  ∀ s ⊆ closedBall x r, MeasurableSet s → InjOn f s → ∀ w : Y → ℝ≥0∞,
    (∫⁻ y in f '' s, w y ∂ν) = ∫⁻ u in s,
      ENNReal.ofReal |(P.T u).toContinuousLinearMap.det| * w (f u) ∂σ

/-- The pointwise scalar whose measurability is used on the source. -/
noncomputable def branchNorm (u : S) : ℝ :=
  ‖((P.grad u).comp (P.T u).symm.toContinuousLinearMap).comp P.frame.toContinuousLinearMap‖

/-- Cost of the actual maximum, not the sum over the fibers. -/
noncomputable def energy (ν : Measure Y) : Measure Y :=
  ν.withDensity (fun y => ENNReal.ofReal ((chartSlope P.chart P.cutoff y)^d))

/-- Radius cancels between the source derivative bound and volume growth. -/
noncomputable def budget (W : ℝ) : ℝ := (3 * ‖P.frame.toContinuousLinearMap‖)^d * W

noncomputable def speeds (u : S) := (singular_witness (P.T u) P.dim).choose

/-- Express an inverse sheet of the disk as a piece in the energy theorem. -/
noncomputable def piece (σ : Measure S) (A : Cell d x r f) : EnergyPiece Y d where
  source := range A.code
  volume := σ.comap A.point
  map := f ∘ A.point
  branch := P.χ ∘ A.sheet.e.symm
  gradient := fun _ => 3 * ‖P.frame.toContinuousLinearMap‖ / r
  inverseNorm := fun z => ‖(P.T (A.point z)).symm.toContinuousLinearMap‖
  singular := fun z => P.speeds (A.point z)

variable [BorelSpace S] [BorelSpace Y] [ProperSpace S]

include P in
omit [FiniteDimensional ℝ E] [Nontrivial E] in
private theorem image_embedding (A : Cell d x r f) :
    MeasurableEmbedding (A.domain.domRestrict f) :=
  ContinuousOn.measurableEmbedding A.meas (P.cont.mono A.sub)
    (A.sheet.inj.mono (subset_closure.trans A.inside))

/-- Measurability is needed for each individual branch, not for a
selection of maximizing indices. -/
theorem measurable_cost (A : Cell d x r f)
    (hm : Measurable fun u : closedBall x r => P.branchNorm u.val) :
    Measurable ((P.piece σ A).cost P.chart) := by
  have hf := P.image_embedding A
  let F : A.domain → ℝ≥0∞ := fun u => ENNReal.ofReal ((P.branchNorm u.val)^d)
  have hF : Measurable F := by
    have hsub : Measurable (fun u : A.domain => (⟨u.val,A.sub u.property⟩ : closedBall x r)) :=
      measurable_subtype_coe.subtype_mk
    exact ((hm.comp hsub).pow_const d).ennreal_ofReal
  suffices (P.piece σ A).cost P.chart = Function.extend (A.domain.domRestrict f) F (fun _ => 0) by
    rw [this]
    exact hf.measurable_extend hF measurable_const
  funext y
  change (range (f ∘ A.point)).indicator (fun z =>
    ENNReal.ofReal ((chartSlope P.chart (P.χ ∘ A.sheet.e.symm) z)^d)) y = _
  rw [A.image, ← Set.range_domRestrict]
  by_cases h : y ∈ range (A.domain.domRestrict f)
  · rw [indicator_of_mem h]
    obtain ⟨u,rfl⟩ := h
    rw [hf.injective.extend_apply, Set.domRestrict_apply, chartSlope,
      (A.sheet.branch_formula P (A.inside (subset_closure u.property))).fderiv]
    rfl
  rw [indicator_of_notMem h, Function.extend_apply' _ _ _ h]

/-- Weighted change of variables on this piece, with the eigenvalue
calculation supplying the product in the target cost. -/
theorem change_on_piece (A : Cell d x r f) (ha : P.AreaFormula σ ν) :
    (∫⁻ y, (P.piece σ A).cost P.chart y ∂ν) =
    ∫⁻ z, ENNReal.ofReal ((chartSlope P.chart (P.piece σ A).branch ((P.piece σ A).map z))^d *
      (∏ i, (P.piece σ A).singular z i)) ∂(P.piece σ A).volume := by
  have hm : MeasurableSet (f '' A.domain) := by
    rw [← Set.range_domRestrict]
    exact (P.image_embedding A).measurableSet_range
  let w := fun y => ENNReal.ofReal ((chartSlope P.chart (P.χ ∘ A.sheet.e.symm) y)^d)
  change (∫⁻ y, (range (f ∘ A.point)).indicator w y ∂ν) = _
  have hi := A.sheet.inj.mono (subset_closure.trans A.inside)
  rw [A.image, lintegral_indicator hm, ha A.domain A.sub A.meas hi w, A.integral]
  apply lintegral_congr
  intro z
  have h : ∏ i, (P.piece σ A).singular z i = |(P.T (A.point z)).toContinuousLinearMap.det| :=
    (singular_witness (P.T (A.point z)) P.dim).choose_spec.2.2.2
  rw [h, mul_comm _ |(P.T (A.point z)).toContinuousLinearMap.det|,
    ENNReal.ofReal_mul (abs_nonneg _)]
  rfl

/-- The distortion condition is used once, on the actual derivative at
the source point corresponding to this element of the cell. -/
theorem piece_conditions (A : Cell d x r f)
    (hm : Measurable fun u : closedBall x r => P.branchNorm u.val)
    (ha : P.AreaFormula σ ν) (hK : ∀ u ∈ closedBall x r, distortion (P.T u) ≤ K) :
    (P.piece σ A).Conditions P.chart ν P.cutoff K := by
  have hspec (z : range A.code) := (singular_witness (P.T (A.point z)) P.dim).choose_spec
  refine ⟨fun z => (A.sheet.branch_formula P (A.mem z)).differentiableAt, ?_,
    fun z => A.sheet.slope_bound P (A.mem z), ?_, ?_,
    fun z => (hspec z).2.2.1, (P.measurable_cost A hm).aemeasurable, P.change_on_piece A ha⟩
  · intro z
    have hc : ContinuousAt (P.chart (f (A.point z))) 0 := by
      unfold chart
      refine ContinuousAt.comp ?_ P.frame.continuous.continuousAt
      rw [map_zero]
      apply OpenPartialHomeomorph.continuousAt_symm
      exact (P.target _).2 ▸ (P.dst _).map_source (P.target _).1
    have ht := hc.tendsto
    rw [P.chart_zero] at ht
    exact ht.eventually (A.sheet.below P (A.mem z))
  · intro z
    exact ⟨div_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) P.radius.le,
      norm_nonneg _,(hspec z).1⟩
  · intro z i
    refine (mul_le_mul_of_nonneg_left ((hspec z).2.1 i)
      (norm_nonneg (P.T (A.point z)).symm.toContinuousLinearMap)).trans ?_
    rw [mul_comm]
    exact hK _ (A.sheet.inside (A.mem z))

omit [BorelSpace S] [MeasurableSpace Y] [BorelSpace Y] in
theorem piece_local (σ : Measure S) (A : Cell d x r f)
    (hL : ∀ u ∈ closedBall x r, 2 + ‖(P.T u).symm.toContinuousLinearMap‖ / r ≤ L) :
    (P.piece σ A).LocalControl P.cutoff L := by
  intro y hy
  obtain ⟨u,hu,rfl⟩ := Cell.extends_to P A hy
  exact A.sheet.local_bound P hu (hL u (A.sheet.inside hu))

omit [BorelSpace S] [ProperSpace S] [MeasurableSpace Y] [BorelSpace Y] in
theorem source_budget {n : ℕ} (A : Fin n → Cell d x r f)
    (hdisj : Pairwise fun i j => Disjoint (A i).domain (A j).domain)
    (hW : 0 ≤ W) (hvol : σ (closedBall x r) ≤ ENNReal.ofReal (W * r^d)) :
    SourceControl (fun i => P.piece σ (A i)) (P.budget W) := by
  have hpos := P.radius
  refine ⟨r, 3 * ‖P.frame.toContinuousLinearMap‖, W, hpos, by positivity, hW, le_rfl,
    fun _ _ => ⟨div_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) hpos.le,le_rfl⟩, ?_⟩
  have h := measure_iUnion (μ := σ) (f := fun i => (A i).domain) hdisj (fun i => (A i).meas)
  rw [tsum_fintype] at h
  calc
    _ = ∑ i, σ (A i).domain := Finset.sum_congr rfl fun i _ => (A i).mass σ
    _ = σ (⋃ i, (A i).domain) := h.symm
    _ ≤ σ (closedBall x r) := measure_mono (iUnion_subset fun i => (A i).sub)
    _ ≤ _ := hvol

/-- The entire cutoff transport from local data for one map of a disk.
Neither multiplicity nor a partition is supplied by the caller. -/
theorem transport (hm : Measurable fun u : closedBall x r => P.branchNorm u.val)
    (ha : P.AreaFormula σ ν) (hW : 0 ≤ W) (hvol : σ (closedBall x r) ≤ ENNReal.ofReal (W * r^d))
    (hK : ∀ u ∈ closedBall x r, distortion (P.T u) ≤ K)
    (hL : ∀ u ∈ closedBall x r, 2 + ‖(P.T u).symm.toContinuousLinearMap‖ / r ≤ L) :
    CutoffTransport d (P.budget W) K L P.cutoff ν (P.energy ν) := by
  obtain ⟨n,A,hcover,hdisj⟩ := P.partition
  have hd : 0 < d := P.dim ▸ Module.finrank_pos (R := ℝ) (M := E)
  refine ⟨hd, mul_nonneg (pow_nonneg (mul_nonneg (by norm_num) (norm_nonneg _)) _) hW,
    P.nonneg, P.chart, n, fun i => P.piece σ (A i), P.chart_zero,
    fun s hs => withDensity_apply _ hs, fun i => P.piece_conditions (A i) hm ha hK,
    fun i => P.piece_local σ (A i) hL, ?_, P.source_budget A hdisj hW hvol⟩
  intro y hy
  obtain ⟨u,hu,rfl,he⟩ := P.active hy
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover hu)
  obtain ⟨z,hz⟩ := (show u ∈ range (A i).point from (A i).points.symm ▸ hi)
  refine ⟨i,z,congrArg f hz,?_⟩
  change P.χ ((A i).sheet.e.symm (f u)) = _
  rw [(A i).sheet.left ((A i).inside (subset_closure hi)), he]

end OneSided.SmoothDisk
