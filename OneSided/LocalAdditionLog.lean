module

public import OneSided.LocalAdditionCoordinates

/-!
# A common logarithm for all adapted charts

A smooth partition of unity averages coordinate differences as vectors
in the tangent space at the first endpoint. Every summand has the same
linearization in the second variable. In each fixed reference chart
the sum is twice continuously differentiable near the diagonal.
-/

@[expose] public section
noncomputable section
open Manifold Bundle Function Filter Set Topology
open scoped ContDiff
namespace OneSided.LocalAddition

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H} [I.Boundaryless]
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {a b y : M}

/-- Coordinate formula, computed in a single fixed chart. -/
def expression (I : ModelWithCorners ℝ W H) [IsManifold I ∞ M]
    (L : ∀ x : M, M → TangentSpace I x) (a : M) (p : W × W) : W :=
  (trivializationAt W (TangentSpace I) a).continuousLinearMapAt ℝ ((extChartAt I a).symm p.1)
    (L _ ((extChartAt I a).symm p.2))

omit [I.Boundaryless] in
theorem expression_apply (L : ∀ x : M, M → TangentSpace I x) {z : M}
    (hy : y ∈ (extChartAt I a).source) (hz : z ∈ (extChartAt I a).source) :
    expression I L a (extChartAt I a y,extChartAt I a z) =
      (trivializationAt W (TangentSpace I) a).continuousLinearMapAt ℝ y (L y z) := by
  unfold expression
  dsimp only
  rw [(extChartAt I a).left_inv hy,(extChartAt I a).left_inv hz]

structure Regular (I : ModelWithCorners ℝ W H) [IsManifold I ∞ M]
    (L : ∀ x : M, M → TangentSpace I x) : Prop where
  zero : ∀ y, L y y = 0
  smooth : ∀ a y, y ∈ (extChartAt I a).source →
    ContDiffAt ℝ 2 (expression I L a) (extChartAt I a y,extChartAt I a y)
  derivative : ∀ a y, y ∈ (extChartAt I a).source →
    HasFDerivAt (fun v => expression I L a (extChartAt I a y,v)) (ContinuousLinearMap.id ℝ W)
      (extChartAt I a y)

def piece (I : ModelWithCorners ℝ W H) [IsManifold I ∞ M]
    (b : M) (c : M → ℝ) (y z : M) : TangentSpace I y :=
  c y • (trivializationAt W (TangentSpace I) b).symmL ℝ y
    (extChartAt I b z - extChartAt I b y)

omit [I.Boundaryless] in
theorem piece_eq (ha : y ∈ (extChartAt I a).source) (hb : y ∈ (extChartAt I b).source)
    (c : M → ℝ) (z : M) :
    (trivializationAt W (TangentSpace I) a).continuousLinearMapAt ℝ y (piece I b c y z) =
      c y • tangentCoordChange I b a y (extChartAt I b z - extChartAt I b y) := by
  rw [piece,map_smul,to_from hb ha]


theorem tangent_transition (ha : y ∈ (extChartAt I a).source)
    (hb : y ∈ (extChartAt I b).source) :
    ContDiffAt ℝ 2 (fun u => tangentCoordChange I b a ((extChartAt I a).symm u))
      (extChartAt I a y) := by
  let t := (extChartAt I b) ∘ (extChartAt I a).symm
  have ht : ContDiffAt ℝ 2 t (extChartAt I a y) := (transition ha hb).of_le (by simp)
  have hs : ContDiffAt ℝ 2 (fderiv ℝ (extChartAt I a ∘ (extChartAt I b).symm))
      (t (extChartAt I a y)) := by
    rw [show t (extChartAt I a y) = extChartAt I b y by simp only [t,comp_apply,
      (extChartAt I a).left_inv ha]]
    exact (transition hb ha).fderiv_right (by norm_num)
  simpa only [tangentCoordChange_def,I.range_eq_univ,fderivWithin_univ] using!
    hs.comp _ ht

theorem piece_smooth (ha : y ∈ (extChartAt I a).source)
    {c : M → ℝ} (hc : ContMDiff I 𝓘(ℝ,ℝ) ∞ c)
    (hs : tsupport c ⊆ (extChartAt I b).source) :
    ContDiffAt ℝ 2 (expression I (piece I b c) a) (extChartAt I a y,extChartAt I a y) := by
  let u := extChartAt I a y
  have hi := inverse_smooth ((extChartAt I a).map_source ha)
  have ht : Tendsto (fun p : W × W => (extChartAt I a).symm p.1)
      (𝓝 (u,u)) (𝓝 y) := by
    simpa only [u,(extChartAt I a).left_inv ha] using!
      (hi.continuousAt.tendsto.comp (continuous_fst.tendsto (extChartAt I a y,extChartAt I a y)))
  by_cases hy : y ∈ tsupport c
  · have hb := hs hy
    have hw : ContDiffAt ℝ 2 (c ∘ (extChartAt I a).symm) u :=
      (contMDiffAt_iff_contDiffAt.mp ((hc _).comp _ hi)).of_le (by simp)
    have htr : ContDiffAt ℝ 2 (extChartAt I b ∘ (extChartAt I a).symm) u :=
      (transition ha hb).of_le (by simp)
    have hd := (hw.comp (u,u) contDiffAt_fst).smul
      (((tangent_transition ha hb).comp (u,u) contDiffAt_fst).clm_apply
        ((htr.comp (u,u) contDiffAt_snd).sub (htr.comp (u,u) contDiffAt_fst)))
    apply hd.congr_of_eventuallyEq
    filter_upwards [ht.eventually ((isOpen_extChartAt_source a).eventually_mem ha),
      ht.eventually ((isOpen_extChartAt_source b).eventually_mem hb)] with p hp hq
    exact piece_eq hp hq c _
  apply (contDiffAt_const (c := (0 : W))).congr_of_eventuallyEq
  filter_upwards [ht.eventually (notMem_tsupport_iff_eventuallyEq.mp hy)] with p hp
  simp only [expression,piece,show c ((extChartAt I a).symm p.1) = 0 from hp,
    zero_smul,map_zero]

theorem piece_derivative (ha : y ∈ (extChartAt I a).source)
    {c : M → ℝ} (hs : tsupport c ⊆ (extChartAt I b).source) :
    HasFDerivAt (fun v => expression I (piece I b c) a (extChartAt I a y,v))
      (c y • ContinuousLinearMap.id ℝ W) (extChartAt I a y) := by
  by_cases hy : y ∈ tsupport c
  · have hb := hs hy
    have hd := (transition_derivative ha hb).sub_const (extChartAt I b y)
    have ht := (((tangentCoordChange I b a y).hasFDerivAt).comp _ hd).const_smul (c y)
    have he : (tangentCoordChange I b a y).comp (tangentCoordChange I a b y) =
        ContinuousLinearMap.id ℝ W := by
      ext v
      exact (tangentCoordChange_comp (w := a) (x := b) (y := a) (z := y)
        (I := I) (v := v) ⟨⟨ha,hb⟩,ha⟩).trans (tangentCoordChange_self ha)
    rw [he] at ht
    apply ht.congr_of_eventuallyEq
    filter_upwards with v
    unfold expression
    dsimp only
    rw [(extChartAt I a).left_inv ha]
    exact piece_eq ha hb _ _
  have he : c y = 0 := (notMem_tsupport_iff_eventuallyEq.mp hy).self_of_nhds
  have hv (v) : expression I (piece I b c) a (extChartAt I a y,v) = 0 := by
    unfold expression
    dsimp only
    rw [(extChartAt I a).left_inv ha,piece,he,zero_smul,map_zero]
  simp only [he,zero_smul,hv]
  exact hasFDerivAt_const _ _

end OneSided.LocalAddition
