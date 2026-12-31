module

public import OneSided.CenteredFamily
public import OneSided.RiemannianHorizontal

/-!
# A common bi-Lipschitz ball for a compact family of frames

Fix one reference frame and write all nearby parametrizations in
its tangent coordinates. Their derivatives at nearby inputs stay
close to the one invertible derivative at the center. A mean value
estimate controls every chord of a small ball, and the Riemannian
secant estimate compares tangent and ambient distances. Compactness
makes the radius and both constants uniform.
-/

@[expose] public section

open Manifold Function Filter Topology Bundle Metric Set

namespace OneSided.CenteredFamily

section Analytic

variable {T X Y : Type} [MetricSpace T] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem bounds_of_derivative {T₀ : X →L[ℝ] Y} {K : ℝ} (hK : 0 < K)
    (h₀ : ∀ u : X, ‖u‖ ≤ K * ‖T₀ u‖) (v : X) (w : Y)
    (h : ‖w - T₀ v‖ ≤ 1/(2*K) * ‖v‖) :
    ‖w‖ ≤ (‖T₀‖ + 1/(2*K)) * ‖v‖ ∧ ‖v‖ ≤ 2*K * ‖w‖ := by
  constructor
  · rw [add_mul]
    exact (norm_le_norm_add_norm_sub' _ (T₀ v)).trans
      (add_le_add (T₀.le_opNorm _) h)
  · have ha := (h₀ v).trans (mul_le_mul_of_nonneg_left
      ((norm_le_insert w (T₀ v)).trans (add_le_add_right h _)) hK.le)
    rw [mul_add,← mul_assoc K (1/(2*K)),show K * (1/(2*K)) = (1 : ℝ)/2 by field_simp] at ha
    linarith only [ha]

private theorem local_norms {g : T → X → Y} {p : T} {K : ℝ}
    (hK : 0 < K) (hl : ∀ u : X, ‖u‖ ≤ K * ‖fderiv ℝ (g p) 0 u‖)
    (hd : ∀ᶠ y : T × X in 𝓝 (p,0), DifferentiableAt ℝ (g y.1) y.2)
    (hc : ContinuousAt (fun y : T × X => fderiv ℝ (g y.1) y.2) (p,0)) :
    ∃ L > (0 : ℝ), ∀ᶠ y : T × X × X in 𝓝 (p,0,0),
      dist (g y.1 y.2.1) (g y.1 y.2.2) ≤ L * dist y.2.1 y.2.2 ∧
      dist y.2.1 y.2.2 ≤ L * dist (g y.1 y.2.1) (g y.1 y.2.2) := by
  let A := fderiv ℝ (g p) 0
  let ε := 1/(2*K)
  have he : 0 < ε := by unfold ε; positivity
  have hh : ∀ᶠ y : T × X in 𝓝 (p,0), DifferentiableAt ℝ (g y.1) y.2 ∧
      ‖fderiv ℝ (g y.1) y.2 - A‖ ≤ ε := by
    filter_upwards [hd,hc.eventually (ball_mem_nhds _ he)] with y hy hy'
    exact ⟨hy,by rw [← dist_eq_norm]; exact (mem_ball.mp hy').le⟩
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp hh
  let L := max (‖A‖ + ε) (2*K)
  refine ⟨L,lt_of_lt_of_le (by positivity : 0 < 2*K) (le_max_right _ _),?_⟩
  filter_upwards [ball_mem_nhds (p,(0 : X),(0 : X)) hr] with y hy
  obtain ⟨t,z,w⟩ := y
  rw [mem_ball,Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff] at hy
  have h₁ (u : X) (hu : u ∈ ball (0 : X) r) :
      DifferentiableAt ℝ (g t) u ∧ ‖fderiv ℝ (g t) u - A‖ ≤ ε :=
    h (y := (t,u)) (max_lt hy.1 (mem_ball.mp hu))
  have h₂ : ‖g t z - g t w - A (z-w)‖ ≤ ε * ‖z-w‖ := by
    exact (convex_ball (0 : X) r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun u hu => (h₁ u hu).1.hasFDerivAt.hasFDerivWithinAt)
      (fun u hu => (h₁ u hu).2) (mem_ball.mpr hy.2.2) (mem_ball.mpr hy.2.1)
  obtain ⟨h₃,h₄⟩ := bounds_of_derivative hK hl _ _ h₂
  change dist (g t z) (g t w) ≤ L * dist z w ∧ dist z w ≤ L * dist (g t z) (g t w)
  rw [dist_eq_norm,dist_eq_norm]
  exact ⟨h₃.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
    h₄.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩

end Analytic

variable {W H M T E V : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [MetricSpace T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [IsManifold I 1 M] [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] (C : CenteredFamily M T E V)
    (h : C.Smooth I) (hj : C.JointParam I)

include h hj in
omit [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] in
private theorem tangent_bounds (p : T) :
    let g := fun t => MetricSpeed.coord I (C.φ p 0) ∘ C.φ t
    ∃ L > (0 : ℝ), ∀ᶠ y : T × (E × V) × (E × V) in 𝓝 (p,0,0),
      dist (g y.1 y.2.1) (g y.1 y.2.2) ≤ L * dist y.2.1 y.2.2 ∧
      dist y.2.1 y.2.2 ≤ L * dist (g y.1 y.2.1) (g y.1 y.2.2) := by
  let a := C.φ p 0
  let P (t : T) := extChartAt I a ∘ C.φ t
  let g (t : T) := MetricSpeed.coord I a ∘ C.φ t
  have hc : IsLocalDiffeomorphAt 𝓘(ℝ,E × V) I 1 (C.φ p) 0 := (h p).self_of_nhds
  let e := hc.mfderivToContinuousLinearEquiv one_ne_zero
  let U : TangentSpace I a →L[ℝ] E × V := e.symm.toContinuousLinearMap
  have hu : ∀ v, ‖v‖ ≤ (‖U‖+1) * ‖fderiv ℝ (g p) 0 v‖ := by
    intro v
    obtain ⟨T,hT,ht⟩ := MetricSpeed.strict_deriv I hc.contMDiffAt
    have he : U (fderiv ℝ (g p) 0 v) = v := by
      unfold g a
      rw [hT.hasFDerivAt.fderiv,ht]
      exact e.symm_apply_apply v
    exact (congrArg norm he.symm).trans_le ((U.le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)))
  have hP : ∀ᶠ y : T × E × V in 𝓝 (p,0), DifferentiableAt ℝ (P y.1) y.2 := by
    filter_upwards [h p,(C.cont p).eventually (chart_source_mem_nhds H a)] with y hy hy'
    exact mdifferentiableAt_iff_differentiableAt.mp
      ((mdifferentiableAt_extChartAt hy').comp _ (hy.mdifferentiableAt one_ne_zero))
  have he : ∀ᶠ y : T × E × V in 𝓝 (p,0), HasFDerivAt (g y.1)
      ((MetricSpeed.frame I a).comp (fderiv ℝ (P y.1) y.2)) y.2 := by
    filter_upwards [hP] with y hy
    exact (MetricSpeed.frame I a).hasFDerivAt.comp _ hy.hasFDerivAt
  have hj' : ContinuousAt (fun y : T × E × V => fderiv ℝ (P y.1) y.2) (p,0) := by
    unfold P a
    rw [C.center]
    exact hj p
  apply local_norms (g := g) (by positivity : 0 < ‖U‖+1) hu
    (he.mono fun _ hy => hy.differentiableAt)
  apply ((continuousAt_const (y := MetricSpeed.frame I a)).clm_comp hj').congr_of_eventuallyEq
  exact he.mono fun _ hy => hy.fderiv

include h hj in
theorem local_bounds (p : T) :
    ∃ L > (0 : ℝ), ∀ᶠ y : T × (E × V) × (E × V) in 𝓝 (p,0,0),
      dist (C.φ y.1 y.2.1) (C.φ y.1 y.2.2) ≤ L * dist y.2.1 y.2.2 ∧
      dist y.2.1 y.2.2 ≤ L * dist (C.φ y.1 y.2.1) (C.φ y.1 y.2.2) := by
  obtain ⟨L,hL,hb⟩ := C.tangent_bounds h hj p
  have h₁ : Tendsto (fun y : T × (E × V) × (E × V) => (y.1,y.2.1))
      (𝓝 (p,0,0)) (𝓝 (p,0)) := (continuous_fst.prodMk continuous_snd.fst).tendsto _
  have h₂ : Tendsto (fun y : T × (E × V) × (E × V) => (y.1,y.2.2))
      (𝓝 (p,0,0)) (𝓝 (p,0)) := (continuous_fst.prodMk continuous_snd.snd).tendsto _
  have ht := ((C.cont p).tendsto.comp h₁).prodMk_nhds ((C.cont p).tendsto.comp h₂)
  refine ⟨2*L,by positivity,?_⟩
  filter_upwards [hb,ht.eventually (MetricSpeed.secants I (C.φ p 0)
    (show (1 : ℝ) < 2 by norm_num))] with y hy hs
  exact ⟨hs.1.trans ((mul_le_mul_of_nonneg_left hy.1 (by norm_num)).trans_eq
      (mul_assoc _ _ _).symm),
    hy.2.trans ((mul_le_mul_of_nonneg_left hs.2 hL.le).trans_eq
      ((mul_assoc _ _ _).symm.trans (by rw [mul_comm L]; rfl)))⟩

variable [CompactSpace T]

include h hj in
/-- A common radius and one constant for both Lipschitz inequalities,
uniform in every frame of the compact parameter space. -/
theorem uniform_bounds :
    ∃ d L : ℝ, 0 < d ∧ 0 < L ∧ ∀ t z w, ‖z‖ ≤ d → ‖w‖ ≤ d →
      dist (C.φ t z) (C.φ t w) ≤ L * dist z w ∧
      dist z w ≤ L * dist (C.φ t z) (C.φ t w) := by
  let R := {x : ℝ // 0 < x}
  have : Nonempty R := ⟨⟨1,zero_lt_one⟩⟩
  let S (a : R × R) : Set T := {t | ∀ z w, ‖z‖ ≤ a.1.val → ‖w‖ ≤ a.1.val →
    dist (C.φ t z) (C.φ t w) ≤ a.2.val * dist z w ∧
    dist z w ≤ a.2.val * dist (C.φ t z) (C.φ t w)}
  have hm {a b : R × R} (h₁ : b.1.val ≤ a.1.val) (h₂ : a.2.val ≤ b.2.val) :
      interior (S a) ⊆ interior (S b) := by
    apply interior_mono
    intro t ht z w hz hw
    obtain ⟨hu,hv⟩ := ht z w (hz.trans h₁) (hw.trans h₁)
    exact ⟨hu.trans (mul_le_mul_of_nonneg_right h₂ dist_nonneg),
      hv.trans (mul_le_mul_of_nonneg_right h₂ dist_nonneg)⟩
  have hd : Directed (· ⊆ ·) (fun a => interior (S a)) := by
    intro a b
    let d : R := ⟨min a.1.val b.1.val,lt_min a.1.property b.1.property⟩
    let L : R := ⟨max a.2.val b.2.val,a.2.property.trans_le (le_max_left _ _)⟩
    exact ⟨(d,L),hm (min_le_left _ _) (le_max_left _ _),
      hm (min_le_right _ _) (le_max_right _ _)⟩
  have hcover : univ ⊆ ⋃ a, interior (S a) := by
    intro p _
    obtain ⟨L,hL,hl⟩ := C.local_bounds h hj p
    obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff.mp hl
    refine mem_iUnion.mpr ⟨(⟨r/2,half_pos hr⟩,⟨L,hL⟩),mem_interior_iff_mem_nhds.mpr ?_⟩
    apply mem_of_superset (ball_mem_nhds p hr)
    intro t ht z w hz hw
    have hz' : dist z 0 < r := (dist_zero_right _).trans_lt (hz.trans_lt (half_lt_self hr))
    have hw' : dist w 0 < r := (dist_zero_right _).trans_lt (hw.trans_lt (half_lt_self hr))
    exact hb (y := (t,z,w)) (max_lt (mem_ball.mp ht) (max_lt hz' hw'))
  obtain ⟨a,ha⟩ := isCompact_univ.elim_directed_cover _ (fun _ => isOpen_interior) hcover hd
  exact ⟨a.1.val,a.2.val,a.1.property,a.2.property,fun t => interior_subset (ha (mem_univ t))⟩

end OneSided.CenteredFamily
