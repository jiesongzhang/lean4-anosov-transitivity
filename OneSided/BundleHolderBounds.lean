module

public import OneSided.BundleHolderChange
public import OneSided.BundleHolderCharts

/-!
# Estimates for the error in tangent transport

Local bounds at a chart center transfer to any chart containing this
point. The commutation error is estimated in operator norm, uniformly
over unit vectors in the fiber.
-/

@[expose] public section
open Manifold Function Bundle Filter Topology
namespace OneSided.BundleHolder

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    {a b p : M}

set_option backward.isDefEq.respectTransparency false in
theorem read_bound (ha : p ∈ domain I a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ y in 𝓝 p, ‖read I a y‖ ≤ B := by
  have hc := (transition_smooth (mem_domain I p) ha).continuousAt.norm
  let C := ‖transition I p a p‖ + 1
  have he : ∀ᶠ y in 𝓝 p, ‖transition I p a y‖ < C := hc.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨A,hA,h₁⟩ := eventually_norm_trivializationAt_lt W (TangentSpace I) p
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C*A,by positivity,?_⟩
  filter_upwards [he,h₁,domain_nhds I p] with y hy hA' hp
  have h : read I a y = (transition I p a y).comp (read I p y) := by
    ext v
    rw [ContinuousLinearMap.comp_apply,transition,ContinuousLinearMap.comp_apply,
      write_read hp]
  rw [h]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hy.le hA'.le (norm_nonneg _) hC)

set_option backward.isDefEq.respectTransparency false in
theorem write_bound (ha : p ∈ domain I a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ y in 𝓝 p, ‖write I a y‖ ≤ B := by
  have hc := (transition_smooth ha (mem_domain I p)).continuousAt.norm
  let C := ‖transition I a p p‖ + 1
  have he : ∀ᶠ y in 𝓝 p, ‖transition I a p y‖ < C := hc.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨A,hA,h₁⟩ := eventually_norm_symmL_trivializationAt_lt W (TangentSpace I) p
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨A*C,by positivity,?_⟩
  filter_upwards [he,h₁,domain_nhds I p] with y hy hA' hp
  have h : write I a y = (write I p y).comp (transition I a p y) := by
    ext v
    rw [ContinuousLinearMap.comp_apply,transition,ContinuousLinearMap.comp_apply,
      write_read hp]
  rw [h]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hA'.le hy.le (norm_nonneg _) hA.le)


theorem carry_bound (ha : p ∈ domain I a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t : M × M in 𝓝 (p,p), ‖carry I a t.1 t.2‖ ≤ K := by
  obtain ⟨B,hB,hb⟩ := read_bound ha
  obtain ⟨D,hD,hd⟩ := write_bound ha
  refine ⟨D*B,by positivity,?_⟩
  filter_upwards [(continuous_fst.tendsto (p,p)).eventually hb,
    (continuous_snd.tendsto (p,p)).eventually hd] with t ht hu
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hu ht (norm_nonneg _) hD)

theorem three_ops {X Y Z A : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    {r : X →L[ℝ] Y} {d : Y →L[ℝ] Z} {w : Z →L[ℝ] A}
    {B C D ρ : ℝ} (hr : ‖r‖ ≤ B) (hd : ‖d‖ ≤ C*ρ) (hw : ‖w‖ ≤ D) (v : X) :
    ‖w (d (r v))‖ ≤ D*C*B*ρ*‖v‖ := by
  have hD := (norm_nonneg _).trans hw
  have hC := (norm_nonneg _).trans hd
  calc
    _ ≤ D * ‖d (r v)‖ := (w.le_opNorm _).trans (by gcongr)
    _ ≤ D * (C*ρ*‖r v‖) := by gcongr; exact (d.le_opNorm _).trans (by gcongr)
    _ ≤ D * (C*ρ*(B*‖v‖)) := by gcongr; exact (r.le_opNorm _).trans (by gcongr)
    _ = _ := by ring

set_option backward.isDefEq.respectTransparency false in
theorem carry_defect [IsRiemannianManifold I M] {g : M → M}
    (hg : ContMDiff I I 2 g) (ha : p ∈ domain I a) (hb : g p ∈ domain I b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t : M × M in 𝓝 (p,p), ∀ v : TangentSpace I t.1,
      ‖mfderiv I I g t.2 (carry I a t.1 t.2 v) -
        carry I b (g t.1) (g t.2) (mfderiv I I g t.1 v)‖ ≤ K * dist t.1 t.2 * ‖v‖ := by
  obtain ⟨B,hB,hr⟩ := read_bound ha
  obtain ⟨C,hC,hd⟩ := vector_lip (derivative_smooth (hg p) ha hb)
  obtain ⟨D,hD,hw⟩ := write_bound hb
  refine ⟨D*C*B,by positivity,?_⟩
  have hx := continuous_fst.tendsto (p,p)
  have hy := (hg.continuous.comp continuous_snd).tendsto (p,p)
  filter_upwards [hx.eventually hr,hy.eventually hw,hd,hx.eventually (domain_near ha),
    hy.eventually (domain_near hb)] with ⟨x,y⟩ hr' hw' hd' hx' hy' v
  change dist (derivative I g a b x) (derivative I g a b y) ≤ _ at hd'
  rw [dist_comm,dist_eq_norm] at hd'
  have h := three_ops hr' hd' hw' v
  change ‖write I b (g y) ((derivative I g a b y - derivative I g a b x)
    (read I a x v))‖ ≤ _ at h
  change g y ∈ domain I b at hy'
  simp only [derivative,sub_apply,ContinuousLinearMap.comp_apply,map_sub,
    write_read hx',write_read hy'] at h
  exact h

end OneSided.BundleHolder

