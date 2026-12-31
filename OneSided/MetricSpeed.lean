module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Tangent norm and metric speed

The chart centered at a point, postcomposed with the inverse tangent
trivialization at the center, has distortion arbitrarily close to one.
For the upper bound on distance, lift a straight segment. For the lower
bound, project an arbitrary sufficiently short path. This also works
in charts with corners and requires differentiability of the curve at
only the point where its speed is computed.
-/

@[expose] public section

open Bundle Set MeasureTheory Manifold Filter Metric
open scoped ENNReal ContDiff Topology NNReal

noncomputable section

namespace OneSided.MetricSpeed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsManifold I 1 M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace normedSpaceTangentSpaceVectorSpace

/-- Tangent coordinates based on the chosen chart. -/
def frame (x : M) : E →L[ℝ] TangentSpace I x :=
  (trivializationAt E (TangentSpace I) x).symmL ℝ x

def coord (x : M) : M → TangentSpace I x := frame I x ∘ extChartAt I x

set_option backward.isDefEq.respectTransparency false in
theorem chart_slope (x : M) {k : ℝ≥0} (hk : 1 < k) :
    ∀ᶠ y in 𝓝 x, ∀ v : TangentSpace I y,
      ‖frame I x (mfderiv% (extChartAt I x) y v)‖ₑ ≤ k * ‖v‖ₑ := by
  have h := eventually_norm_symmL_trivializationAt_self_comp_lt E (TangentSpace I) x
    (NNReal.one_lt_coe.mpr hk)
  filter_upwards [h,chart_source_mem_nhds H x] with y hy h'y v
  let T := frame I x ∘L (trivializationAt E (TangentSpace I) x).continuousLinearMapAt ℝ y
  have hn : ‖T‖ₑ < k := by
    change ‖T‖ < (k : ℝ) at hy
    simp only [eNorm, nnNorm]
    exact mod_cast hy
  have hb := (T.le_opENorm v).trans (mul_le_mul_left hn.le _)
  unfold T at hb
  rw [ContinuousLinearMap.comp_apply,TangentBundle.continuousLinearMapAt_trivializationAt h'y] at hb
  exact hb

set_option backward.isDefEq.respectTransparency false in
theorem inverse_slope (x : M) {k : ℝ≥0} (hk : 1 < k) :
    ∀ᶠ z in 𝓝[range I] (extChartAt I x x), ∀ v : E,
      ‖mfderiv[range I] (extChartAt I x).symm z v‖ₑ ≤ k * ‖frame I x v‖ₑ := by
  have h := eventually_norm_symmL_trivializationAt_comp_self_lt E (TangentSpace I) x
    (NNReal.one_lt_coe.mpr hk)
  have he : ∀ᶠ y in 𝓝 x, ∀ v : E,
      ‖mfderiv[range I] (extChartAt I x).symm (extChartAt I x y) v‖ₑ ≤
        k * ‖frame I x v‖ₑ := by
    filter_upwards [h,chart_source_mem_nhds H x] with y hy h'y v
    let C := trivializationAt E (TangentSpace I) x
    let T := C.symmL ℝ y ∘L C.continuousLinearMapAt ℝ x
    have hn : ‖T‖ₑ < k := by
      change ‖T‖ < (k : ℝ) at hy
      simp only [eNorm, nnNorm]
      exact mod_cast hy
    have hb := (T.le_opENorm (frame I x v)).trans (mul_le_mul_left hn.le _)
    have hx : x ∈ C.baseSet := FiberBundle.mem_baseSet_trivializationAt' x
    have hw : C.continuousLinearMapAt ℝ x (frame I x v) = v :=
      C.continuousLinearMapAt_symmL hx v
    unfold T at hb
    rw [ContinuousLinearMap.comp_apply, hw] at hb
    unfold C at hb
    rw [TangentBundle.symmL_trivializationAt h'y] at hb
    have hxy : (extChartAt I x).symm (extChartAt I x y) = y :=
      (extChartAt I x).left_inv (by simpa using h'y)
    have hn' {a b : M} (heq : a = b) (u : TangentSpace I a) :
        ‖u‖ₑ = ‖(show TangentSpace I b from u)‖ₑ := by subst b; rfl
    exact (hn' hxy _).trans_le hb
  have hc : Tendsto (extChartAt I x).symm (𝓝[range I] (extChartAt I x x)) (𝓝 x) := by
    simpa using (continuousAt_extChartAt_symm (I := I) x).continuousWithinAt
      (s := range I) |>.tendsto
  filter_upwards [hc.eventually he,extChartAt_target_mem_nhdsWithin x] with z hz hz'
  rwa [(extChartAt I x).right_inv hz'] at hz

variable [IsRiemannianManifold I M]

set_option backward.isDefEq.respectTransparency false in
/-- Bound the distance by the length of a straight segment lifted from the chart. -/
theorem upper_pair (x : M) {k : ℝ≥0} (hk : 1 < k) :
    ∃ S ∈ 𝓝 x, ∀ y ∈ S, ∀ z ∈ S, edist z y ≤ k * edist (coord I x z) (coord I x y) := by
  let U := (extChartAt I x).target ∩ {z | ∀ v : E,
    ‖mfderiv[range I] (extChartAt I x).symm z v‖ₑ ≤ k * ‖frame I x v‖ₑ}
  obtain ⟨r,hr,hu⟩ : ∃ r > 0, ball (extChartAt I x x) r ∩ range I ⊆ U :=
    mem_nhdsWithin_iff.mp (inter_mem (extChartAt_target_mem_nhdsWithin x) (inverse_slope I x hk))
  have hpre : (extChartAt I x) ⁻¹' (ball (extChartAt I x x) r ∩ range I) ∈ 𝓝 x := by
    apply extChartAt_preimage_mem_nhds_of_mem_nhdsWithin (by simp)
    rw [inter_comm]
    exact inter_mem_nhdsWithin _ (ball_mem_nhds _ hr)
  refine ⟨_,inter_mem hpre (chart_source_mem_nhds H x),?_⟩
  rintro y ⟨hy,h'y⟩ z ⟨hz,h'z⟩
  let η := ContinuousAffineMap.lineMap (R := ℝ) (extChartAt I x z) (extChartAt I x y)
  let γ := (extChartAt I x).symm ∘ η
  have hs : Icc 0 1 ⊆ η ⁻¹' U := by
    rw [← image_subset_iff]
    simp only [ContinuousAffineMap.coe_lineMap_eq, ← segment_eq_image_lineMap, η]
    exact (((convex_ball _ _).inter I.convex_range).segment_subset hz hy).trans hu
  have hη : CMDiff[Icc 0 1] 1 η :=
    (contMDiff_iff_contDiff.mpr η.contDiff).contMDiffOn
  have hγ : CMDiff[Icc 0 1] 1 γ :=
    (contMDiffOn_extChartAt_symm x).comp hη fun _ ht => (hs ht).1
  rw [IsRiemannianManifold.out (I := I)]
  apply (riemannianEDist_le_pathELength hγ (by simp [γ,η,ContinuousAffineMap.coe_lineMap_eq,h'z])
    (by simp [γ,η,ContinuousAffineMap.coe_lineMap_eq,h'y]) zero_le_one).trans
  rw [pathELength_eq_lintegral_mfderivWithin_Icc]
  have hconst : (k : ℝ≥0∞) * edist (coord I x z) (coord I x y) =
      ∫⁻ _ in Icc (0 : ℝ) 1, (k : ℝ≥0∞) * ‖frame I x (extChartAt I x y - extChartAt I x z)‖ₑ := by
    rw [edist_comm,eDist_eq_eNorm_sub,map_sub]
    simp [coord]
  rw [hconst]
  apply setLIntegral_mono' measurableSet_Icc
  intro t ht
  have hcomp : mfderiv[Icc 0 1] γ t =
      mfderiv[range I] (extChartAt I x).symm (η t) ∘L mfderiv[Icc 0 1] η t := by
    apply mfderivWithin_comp
    · exact mdifferentiableWithinAt_extChartAt_symm (hs ht).1
    · exact hη.mdifferentiableOn one_ne_zero t ht
    · exact fun _ ht' => extChartAt_target_subset_range x (hs ht').1
    · rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
      exact uniqueDiffOn_Icc zero_lt_one t ht
  have hline : (mfderiv[Icc 0 1] η t 1 : E) = extChartAt I x y - extChartAt I x z := by
    rw [mfderivWithin_eq_fderivWithin, fderivWithin_eq_fderiv
      (uniqueDiffOn_Icc zero_lt_one _ ht) (ContinuousAffineMap.differentiableAt _)]
    change fderiv ℝ η t 1 = _
    simp [η]
  have hv : mfderiv[Icc 0 1] γ t 1 =
      mfderiv[range I] (extChartAt I x).symm (η t) (mfderiv[Icc 0 1] η t 1) :=
    congr($hcomp 1)
  rw [hv]
  refine ((hs ht).2 _).trans ?_
  rw [hline]

omit [IsRiemannianManifold I M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
set_option backward.isDefEq.respectTransparency false in
private theorem short_path (x : M) {k : ℝ≥0}
    {γ : ℝ → M} (hγ : ContMDiffOn 𝓘(ℝ,ℝ) I 1 γ (Icc 0 1))
    (hs : MapsTo γ (Icc 0 1) (chartAt H x).source)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ v : TangentSpace I (γ t),
      ‖frame I x (mfderiv% (extChartAt I x) (γ t) v)‖ₑ ≤ k * ‖v‖ₑ) :
    edist (coord I x (γ 0)) (coord I x (γ 1)) ≤ k * pathELength I γ 0 1 := by
  let c := extChartAt I x ∘ γ
  have hc : ContDiffOn ℝ 1 c (Icc 0 1) :=
    contMDiffOn_iff_contDiffOn.mp (contMDiffOn_extChartAt.comp hγ hs)
  let p := frame I x ∘ c
  have hp : ContDiffOn ℝ 1 p (Icc 0 1) := (frame I x).contDiff.comp_contDiffOn hc
  rw [edist_comm,eDist_eq_eNorm_sub]
  apply (eNorm_sub_le_lintegral_derivWithin_Icc_of_contDiffOn_Icc hp zero_le_one).trans
  rw [pathELength_eq_lintegral_mfderivWithin_Icc,← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  apply setLIntegral_mono' measurableSet_Icc
  intro t ht
  have hu := uniqueDiffOn_Icc zero_lt_one t ht
  have ht' : mfderiv[Icc 0 1] c t =
      mfderiv% (extChartAt I x) (γ t) ∘L mfderiv[Icc 0 1] γ t := by
    apply mfderiv_comp_mfderivWithin
    · exact mdifferentiableAt_extChartAt (hs ht)
    · exact hγ.mdifferentiableOn one_ne_zero t ht
    · exact uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr hu
  rw [← fderivWithin_derivWithin,show p = frame I x ∘ c from rfl,fderiv_comp_fderivWithin _
    (frame I x).differentiableAt (hc.differentiableOn one_ne_zero _ ht) hu,
    (frame I x).fderiv,ContinuousLinearMap.comp_apply]
  have hc' : fderivWithin ℝ c (Icc 0 1) t 1 = (mfderiv[Icc 0 1] c t 1 : E) := by
    rw [mfderivWithin_eq_fderivWithin]
    rfl
  have hv : mfderiv[Icc 0 1] c t 1 =
      mfderiv% (extChartAt I x) (γ t) (mfderiv[Icc 0 1] γ t 1) :=
    congr($ht' 1)
  rw [hc',hv]
  exact hb _ ht _

set_option backward.isDefEq.respectTransparency false in
/-- A short path cannot leave the region where the chart is nearly isometric. -/
theorem lower_pair (x : M) {k : ℝ≥0} (hk : 1 < k) :
    ∃ S ∈ 𝓝 x, ∀ y ∈ S, ∀ z ∈ S, edist (coord I x z) (coord I x y) ≤ k * edist z y := by
  let U := (chartAt H x).source ∩ {y | ∀ v : TangentSpace I y,
    ‖frame I x (mfderiv% (extChartAt I x) y v)‖ₑ ≤ k * ‖v‖ₑ}
  have hu : U ∈ 𝓝 x := inter_mem (chart_source_mem_nhds H x) (chart_slope I x hk)
  obtain ⟨r,hr,hU⟩ := Metric.mem_nhds_iff.mp hu
  refine ⟨ball x (r/4),ball_mem_nhds x (by positivity),fun y hy z hz => ?_⟩
  have hhalf : 0 < r / 2 := by positivity
  have hs : edist z y < ENNReal.ofReal (r/2) := by
    rw [edist_dist,ENNReal.ofReal_lt_ofReal_iff hhalf]
    linarith [mem_ball.mp hy,mem_ball.mp hz,dist_triangle_right z y x]
  by_contra! h
  have hk' : (k : ℝ≥0∞) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hk).ne'
  have hd : edist z y < edist (coord I x z) (coord I x y) / k := by
    rw [ENNReal.lt_div_iff_mul_lt (Or.inl hk') (Or.inl ENNReal.coe_ne_top),mul_comm]
    exact h
  have he : riemannianEDist I z y < min (ENNReal.ofReal (r/2)) (edist (coord I x z) (coord I x y) / k) := by
    rw [← IsRiemannianManifold.out]
    exact lt_min hs hd
  obtain ⟨γ,hx,hy',hγ,hg⟩ := exists_lt_of_riemannianEDist_lt he
  have hl : MapsTo γ (Icc (0 : ℝ) 1) U := by
    intro t ht
    apply hU
    have he' : edist z (γ t) < ENNReal.ofReal (r/2) := by
      rw [IsRiemannianManifold.out (I := I)]
      have hshort := riemannianEDist_le_pathELength (hγ.mono
        (Icc_subset_Icc le_rfl ht.2)) hx (rfl : γ t = γ t) ht.1
      exact (hshort.trans (pathELength_mono le_rfl ht.2)).trans_lt (lt_min_iff.mp hg).1
    rw [edist_dist,ENNReal.ofReal_lt_ofReal_iff hhalf] at he'
    exact mem_ball.mpr (by linarith [mem_ball.mp hz,dist_triangle_left (γ t) x z])
  have hp := short_path I x hγ (fun _ ht => (hl ht).1) (k := k) fun _ ht => (hl ht).2
  rw [hx,hy'] at hp
  have hq := (ENNReal.lt_div_iff_mul_lt (Or.inl hk') (Or.inl ENNReal.coe_ne_top)).mp
    (lt_min_iff.mp hg).2
  rw [mul_comm] at hq
  exact hp.not_gt hq

/-- In tangent coordinates both distortion factors tend to one as
both endpoints tend to the center. -/
theorem secants (x : M) {k : ℝ} (hk : 1 < k) :
    ∀ᶠ yz : M × M in 𝓝 (x,x),
      dist yz.1 yz.2 ≤ k * dist (coord I x yz.1) (coord I x yz.2) ∧
      dist (coord I x yz.1) (coord I x yz.2) ≤ k * dist yz.1 yz.2 := by
  lift k to ℝ≥0 using (zero_le_one.trans hk.le)
  obtain ⟨S,hS,h₁⟩ := upper_pair I x (NNReal.one_lt_coe.mp hk)
  obtain ⟨T,hT,h₂⟩ := lower_pair I x (NNReal.one_lt_coe.mp hk)
  filter_upwards [prod_mem_nhds hS hS,prod_mem_nhds hT hT] with yz hy hz
  constructor
  · have he := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (edist_ne_top _ _)) (h₁ _ hy.2 _ hy.1)
    rwa [ENNReal.toReal_mul,ENNReal.coe_toReal,← dist_edist,← dist_edist] at he
  · have he := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (edist_ne_top _ _)) (h₂ _ hz.2 _ hz.1)
    rwa [ENNReal.toReal_mul,ENNReal.coe_toReal,← dist_edist,← dist_edist] at he

theorem upper (x : M) {k : ℝ≥0} (hk : 1 < k) :
    ∀ᶠ y in 𝓝 x, edist x y ≤ k * edist (coord I x x) (coord I x y) := by
  obtain ⟨S,hS,h⟩ := upper_pair I x hk
  exact eventually_of_mem hS fun _ hy => h _ hy _ (mem_of_mem_nhds hS)

theorem lower (x : M) {k : ℝ≥0} (hk : 1 < k) :
    ∀ᶠ y in 𝓝 x, edist (coord I x x) (coord I x y) ≤ k * edist x y := by
  obtain ⟨S,hS,h⟩ := lower_pair I x hk
  exact eventually_of_mem hS fun _ hy => h _ hy _ (mem_of_mem_nhds hS)

omit [IsRiemannianManifold I M] [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
  [RiemannianBundle (fun x : M => TangentSpace I x)] in
set_option backward.isDefEq.respectTransparency false in
/-- The derivative of a curve written in tangent coordinates is its velocity. -/
theorem coord_deriv {p : ℝ → M} (hp : MDifferentiableAt 𝓘(ℝ,ℝ) I p 0) :
    HasDerivAt (coord I (p 0) ∘ p) (mfderiv 𝓘(ℝ,ℝ) I p 0 1) 0 := by
  let c := extChartAt I (p 0) ∘ p
  have hx : p 0 ∈ (chartAt H (p 0)).source := by simp
  have hc : DifferentiableAt ℝ c 0 :=
    mdifferentiableAt_iff_differentiableAt.mp ((mdifferentiableAt_extChartAt hx).comp 0 hp)
  have hd := ((frame I (p 0)).hasFDerivAt.comp 0 hc.hasFDerivAt).hasDerivAt
  have ha : mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) c 0 =
      mfderiv% (extChartAt I (p 0)) (p 0) ∘L mfderiv 𝓘(ℝ,ℝ) I p 0 :=
    mfderiv_comp 0 (mdifferentiableAt_extChartAt hx) hp
  have hb : fderiv ℝ c 0 1 = mfderiv% (extChartAt I (p 0)) (p 0)
      (mfderiv 𝓘(ℝ,ℝ) I p 0 1) := by
    rw [mfderiv_eq_fderiv] at ha
    exact congr($ha 1)
  have he : frame I (p 0) (fderiv ℝ c 0 1) = mfderiv 𝓘(ℝ,ℝ) I p 0 1 := by
    rw [hb,← TangentBundle.continuousLinearMapAt_trivializationAt hx]
    exact (trivializationAt E (TangentSpace I) (p 0)).symmL_continuousLinearMapAt
      (FiberBundle.mem_baseSet_trivializationAt' _) _
  change HasDerivAt _ (frame I (p 0) (fderiv ℝ c 0 1)) _ at hd
  rw [he] at hd
  exact hd

private theorem squeeze {u v : ℝ → ℝ} {a : ℝ}
    (hv : Tendsto v (𝓝[≠] 0) (𝓝 a))
    (hl : ∀ k : ℝ, 1 < k → ∀ᶠ t in 𝓝[≠] 0, v t ≤ k * u t)
    (hu : ∀ k : ℝ, 1 < k → ∀ᶠ t in 𝓝[≠] 0, u t ≤ k * v t) :
    Tendsto u (𝓝[≠] 0) (𝓝 a) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    have hh : ∀ᶠ k : ℝ in 𝓝[>] 1, k * b < a :=
      (continuousWithinAt_id.mul continuousWithinAt_const).eventually
        (gt_mem_nhds (show (1 : ℝ) * b < a by simpa))
    obtain ⟨k,hk,hb'⟩ := (Eventually.and (show ∀ᶠ k : ℝ in 𝓝[>] 1, 1 < k from self_mem_nhdsWithin) hh).exists
    filter_upwards [hl k hk,hv.eventually (lt_mem_nhds hb')] with t ht ht'
    exact lt_of_mul_lt_mul_left (ht'.trans_le ht) (zero_le_one.trans (le_of_lt hk))
  · intro b hb
    have hh : ∀ᶠ k : ℝ in 𝓝[>] 1, k * a < b :=
      (continuousWithinAt_id.mul continuousWithinAt_const).eventually
        (gt_mem_nhds (show (1 : ℝ) * a < b by simpa))
    obtain ⟨k,hk,hb'⟩ := (Eventually.and (show ∀ᶠ k : ℝ in 𝓝[>] 1, 1 < k from self_mem_nhdsWithin) hh).exists
    filter_upwards [hu k hk,(hv.const_mul k).eventually (gt_mem_nhds hb')] with t ht ht'
    exact ht.trans_lt ht'

/-- At every point where a curve is differentiable, its metric speed
is the Riemannian norm of its tangent vector. -/
theorem speed {p : ℝ → M} (hp : MDifferentiableAt 𝓘(ℝ,ℝ) I p 0) :
    Tendsto (fun t : ℝ => dist (p t) (p 0) / |t|) (𝓝[≠] 0)
      (𝓝 ‖mfderiv 𝓘(ℝ,ℝ) I p 0 1‖) := by
  let c := coord I (p 0) ∘ p
  have hv : Tendsto (fun t : ℝ => dist (c t) (c 0) / |t|) (𝓝[≠] 0)
      (𝓝 ‖mfderiv 𝓘(ℝ,ℝ) I p 0 1‖) := by
    simpa only [norm_smul,norm_inv,Real.norm_eq_abs,zero_add,← dist_eq_norm,
      div_eq_inv_mul,c] using (coord_deriv I hp).tendsto_slope_zero.norm
  have ht : Tendsto p (𝓝[≠] 0) (𝓝 (p 0)) := hp.continuousAt.continuousWithinAt
  have hpairs : Tendsto (fun t => (p t,p 0)) (𝓝[≠] 0) (𝓝 (p 0,p 0)) :=
    ht.prodMk_nhds tendsto_const_nhds
  apply squeeze hv
  · intro k hk
    filter_upwards [hpairs.eventually (secants I _ hk)] with t h
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h.2 (abs_nonneg _)
  · intro k hk
    filter_upwards [hpairs.eventually (secants I _ hk)] with t h
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h.1 (abs_nonneg _)

end OneSided.MetricSpeed
