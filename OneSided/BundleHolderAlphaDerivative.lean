module

public import OneSided.BundleHolderAlphaComposition
public import OneSided.BundleHolderBounds
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Intrinsic two-point Hölder bounds

In fixed tangent trivializations the intrinsic derivative is the derivative
of the coordinate map. Composing with the chart converts coordinate
distance to Riemannian distance.
-/

@[expose] public section
open Manifold Function Bundle Filter Topology
open scoped ContDiff
namespace OneSided.BundleHolder

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [I.Boundaryless] [IsManifold I ∞ M]
    {a b p : M} {g : M → M}

set_option backward.isDefEq.respectTransparency false in
theorem derivative_eq_coord (hg : COneHolder I g) (ha : p ∈ domain I a) (hb : g p ∈ domain I b) :
    derivative I g a b p =
      fderiv ℝ (extChartAt I b ∘ g ∘ (extChartAt I a).symm) (extChartAt I a p) := by
  change p ∈ (chartAt H a).source at ha
  change g p ∈ (chartAt H b).source at hb
  have ha' : p ∈ (extChartAt I a).source := by rwa [extChartAt_source I]
  have hs := (LocalAddition.inverse_smooth ((extChartAt I a).map_source ha')).mdifferentiableAt
    (by simp)
  have hd := hg.c1.mdifferentiable one_ne_zero ((extChartAt I a).symm (extChartAt I a p))
  have hb' : (g ∘ (extChartAt I a).symm) (extChartAt I a p) ∈ (chartAt H b).source := by
    rwa [comp_apply,(extChartAt I a).left_inv ha']
  ext v
  have h := mfderiv_comp_apply (extChartAt I a p)
    (mdifferentiableAt_extChartAt (I := I) hb') (hd.comp _ hs) v
  rw [mfderiv_eq_fderiv,mfderiv_comp_apply _ hd hs] at h
  let A (q : M) : W := mfderiv I 𝓘(ℝ,W) (extChartAt I b) (g q) (mfderiv I I g q
    (mfderiv 𝓘(ℝ,W) I (extChartAt I a).symm (extChartAt I a p) v))
  rw [derivative,read,write,TangentBundle.continuousLinearMapAt_trivializationAt hb,
    TangentBundle.symmL_trivializationAt ha,I.range_eq_univ,mfderivWithin_univ]
  exact (congrArg A ((extChartAt I a).left_inv ha').symm).trans h.symm

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]

theorem derivative_holder (hg : COneHolder I g) (ha : p ∈ domain I a) (hb : g p ∈ domain I b) :
    LocalHolder (derivative I g a b) p := by
  have ha' : p ∈ (extChartAt I a).source := by rw [extChartAt_source I]; exact ha
  have hb' : g p ∈ (extChartAt I b).source := by rw [extChartAt_source I]; exact hb
  have hs := (LocalAddition.chart_smooth ha').of_le (m := 1) (by simp)
  obtain ⟨K,hK,h⟩ := vector_lip hs
  apply ((hg.chart ha' hb').comp_lip hs.continuousAt hK h).congr
  filter_upwards [domain_near ha,hg.c1.continuous.continuousAt.eventually
    (domain_near hb)] with y hy hz
  exact (derivative_eq_coord hg hy hz).symm

set_option backward.isDefEq.respectTransparency false in
theorem carry_defect_holder
    (hg : COneHolder I g) (ha : p ∈ domain I a) (hb : g p ∈ domain I b) :
    ∃ K α : ℝ, 0 ≤ K ∧ 0 < α ∧ α ≤ 1 ∧ ∀ᶠ t : M × M in 𝓝 (p,p), ∀ v : TangentSpace I t.1,
      ‖mfderiv I I g t.2 (carry I a t.1 t.2 v) -
        carry I b (g t.1) (g t.2) (mfderiv I I g t.1 v)‖ ≤ K * dist t.1 t.2 ^ α * ‖v‖ := by
  obtain ⟨B,hB,hr⟩ := read_bound ha
  obtain ⟨C,α,hC,hα,hα',hd⟩ := derivative_holder hg ha hb
  obtain ⟨D,hD,hw⟩ := write_bound hb
  refine ⟨D*C*B,α,by positivity,hα,hα',?_⟩
  have hx := continuous_fst.tendsto (p,p)
  have hy := (hg.c1.continuous.comp continuous_snd).tendsto (p,p)
  filter_upwards [hx.eventually hr,hy.eventually hw,hd,hx.eventually (domain_near ha),
    hy.eventually (domain_near hb)] with ⟨x,y⟩ hr' hw' hd' hx' hy' v
  change dist (derivative I g a b y) (derivative I g a b x) ≤ _ at hd'
  rw [dist_eq_norm] at hd'
  have h := three_ops hr' hd' hw' v
  change ‖write I b (g y) ((derivative I g a b y - derivative I g a b x)
    (read I a x v))‖ ≤ _ at h
  change g y ∈ domain I b at hy'
  simp only [derivative,sub_apply,ContinuousLinearMap.comp_apply,map_sub,
    write_read hx',write_read hy'] at h
  exact h

end OneSided.BundleHolder


