module

public import OneSided.SliceEstimates
public import OneSided.AmbientFrames

/-!
# From normalization at each center to uniform leaf frames

Compare the two lifts at a nearby fixed center. Their horizontal
length agrees to first order with that in the moving chart. Their
vertical displacement is negligible because the original chord was
horizontal. The fixed horizontal metric estimate can therefore be
used on moving slices. Compactness supplies a common radius.
-/

@[expose] public section
open Function Filter Set Metric Topology
namespace OneSided.BlockCharts

private theorem transfer_metric {u t e b h k d : ℝ} (hu : 1 < u) (ht : u < t)
    (he : e * ((u+1) * t) = t-u) (hb : 0 ≤ b)
    (hh : h ≤ u * d) (hd : d ≤ u * h)
    (h₁ : |h-k| ≤ e*b) (h₂ : |d-b| ≤ e*b) :
    b ≤ t * k ∧ k ≤ t * b := by
  obtain ⟨h₃,h₄⟩ := abs_le.mp h₁
  obtain ⟨h₅,h₆⟩ := abs_le.mp h₂
  have hu' := zero_lt_one.trans hu
  have ht' := hu'.trans ht
  have h₇ : b ≤ u*k + (u+1)*e*b := by
    linarith only [mul_le_mul_of_nonneg_left h₄ hu'.le,h₅,hd]
  have h₈ : k ≤ u*b + (u+1)*e*b := by
    linarith only [mul_le_mul_of_nonneg_left h₆ hu'.le,h₃,hh]
  have h₉ := congrArg (fun x => x*b) he
  constructor
  · apply le_of_mul_le_mul_left _ hu'
    linarith only [mul_le_mul_of_nonneg_left h₇ ht'.le,h₉]
  · have h₁₀ : (u+1)*e*b ≤ (t-u)*b := by
      apply le_of_mul_le_mul_left _ ht'
      linarith only [h₉,le_mul_of_one_le_left (mul_nonneg (sub_nonneg.mpr ht.le) hb)
        (hu.trans ht).le]
    linarith only [h₈,h₁₀]

variable {M E V : Type} [MetricSpace M] [CompactSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {f : M ≃ₜ M} {B : BlockCharts f E V}
  {C : Cocycle (⇑f) E} {H : C.StepCharts}

namespace HolderChords

variable (G : B.HolderChords H.J)

include G in
private theorem transfer_slices (P : B.StableModel) (hi : LocallyLipschitz f.symm)
    (h : B.HorizontalMetric) (x : M) {t : ℝ} (ht : 1 < t) :
    ∃ δ > (0 : ℝ), ∀ y p q, dist x p < δ → dist x q < δ → dist y p < δ → dist p q < δ →
      (P.coord y p).2 = (P.coord y q).2 →
      dist p q ≤ t * dist (P.coord y p).1 (P.coord y q).1 ∧
      dist (P.coord y p).1 (P.coord y q).1 ≤ t * dist p q := by
  obtain ⟨u,hu,hut⟩ := exists_between ht
  have ht' := zero_lt_one.trans ht
  have hu' := zero_lt_one.trans hu
  let e := (t-u) / ((u+1) * t)
  have he : 0 < e := div_pos (sub_pos.mpr hut) (by positivity)
  obtain ⟨R,hR⟩ := B.transition_bounds he
  obtain ⟨r,hr,h'⟩ := Metric.eventually_nhds_iff.mp (h x u hu)
  obtain ⟨d,hd,hc⟩ := P.coord_small (lt_min hR.pos (half_pos hr))
  obtain ⟨a,ha,hv⟩ := P.vertical_transfer hi (div_pos he B.posA)
  obtain ⟨b,hb,hh⟩ := G.horizontal_transfer P hi he
  refine ⟨min d (min a b),lt_min hd (lt_min ha hb),fun y p q hp hq hy hpq h₁ => ?_⟩
  obtain ⟨hp₁,hp₂⟩ := lt_min_iff.mp hp
  obtain ⟨hp₃,hp₄⟩ := lt_min_iff.mp hp₂
  obtain ⟨hy₁,hy₂⟩ := lt_min_iff.mp (lt_min_iff.mp hy).2
  obtain ⟨hq₁,hq₂⟩ := lt_min_iff.mp (lt_min_iff.mp hpq).2
  obtain ⟨ep,_,mp⟩ := hc _ _ hp₁
  obtain ⟨eq,_,mq⟩ := hc _ _ (lt_min_iff.mp hq).1
  let z := P.coord x p
  let w := P.coord x q
  have hz : dist z 0 ≤ min R (r/2) := mem_closedBall.mp mp
  have hw : dist w 0 ≤ min R (r/2) := mem_closedBall.mp mq
  have hu₁ : dist (z.1,w.1,z.2) (0,0,0) < r := by
    have h₁ := (hz.trans (min_le_right _ _)).trans_lt (half_lt_self hr)
    have h₂ := (hw.trans (min_le_right _ _)).trans_lt (half_lt_self hr)
    exact max_lt (max_lt_iff.mp h₁).1 (max_lt (max_lt_iff.mp h₂).1 (max_lt_iff.mp h₁).2)
  obtain ⟨h₃,h₄⟩ := h' hu₁
  change dist (B.φ x z) (B.φ x (w.1,z.2)) ≤ u * dist z.1 w.1 at h₃
  change dist z.1 w.1 ≤ u * dist (B.φ x z) (B.φ x (w.1,z.2)) at h₄
  rw [show B.φ x z = p from ep] at h₃ h₄
  refine transfer_metric hu hut (div_mul_cancel₀ _ (by positivity)) dist_nonneg h₄ h₃
    (hh x y p q hp₄ hy₂ hq₂) ?_
  have hm : (w.1,z.2) ∈ closedBall (0 : E × V) R := mem_closedBall.mpr
    (max_le ((le_max_left _ _).trans (hw.trans (min_le_left _ _)))
      ((le_max_right _ _).trans (hz.trans (min_le_left _ _))))
  have hh' := hR.chart x w (mem_closedBall.mpr (hw.trans (min_le_left _ _))) _ hm
  rw [show B.φ x w = q from eq,Prod.dist_eq,dist_self,max_eq_right dist_nonneg] at hh'
  have h₅ := (hh'.trans (mul_le_mul_of_nonneg_left
    (hv x y p q hp₃ hy₁ hq₁ h₁) B.posA.le))
  rw [← mul_assoc,mul_div_cancel₀ _ B.posA.ne'] at h₅
  rw [abs_le]
  constructor <;> linarith only [h₅,dist_triangle p q (B.φ x (w.1,z.2)),
    dist_triangle_right p q (B.φ x (w.1,z.2))]

private theorem eval_center {ι : Type} {l : Filter ι} {y : ι → M} {z : ι → E × V}
    {x : M} (hy : Tendsto y l (𝓝 x)) (hz : Tendsto z l (𝓝 0)) :
    Tendsto (fun i => B.φ (y i) (z i)) l (𝓝 x) := by
  obtain ⟨R,h⟩ := B.transition_bounds zero_lt_one
  have ht : Tendsto (fun i => B.A * dist (z i) 0 + dist (y i) x) l (𝓝 0) := by
    simpa only [mul_zero,add_zero] using
      ((tendsto_iff_dist_tendsto_zero.mp hz).const_mul B.A).add (tendsto_iff_dist_tendsto_zero.mp hy)
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [hz.eventually (closedBall_mem_nhds _ h.pos)] with i hi
  have hu := h.chart (y i) _ hi _ (mem_closedBall_self h.pos.le)
  rw [B.center] at hu
  exact (dist_triangle _ (y i) _).trans (add_le_add hu le_rfl)

include G in
/-- Uniform normalization on the original horizontal slices follows
from pointwise normalization, the ambient comparisons and compactness. -/
theorem uniform_horizontal (P : B.StableModel) (hi : LocallyLipschitz f.symm)
    (h : B.HorizontalMetric) : B.UniformHorizontalMetric := by
  intro t ht
  obtain ⟨d,hd,himage⟩ := P.coord_image
  let Q (x : M) (_ : M) (z w : E × V) := z.2 = w.2 →
    dist (B.φ x z) (B.φ x w) ≤ t * dist z.1 w.1 ∧
    dist z.1 w.1 ≤ t * dist (B.φ x z) (B.φ x w)
  have hnear (x : M) : ∀ᶠ p : M × M × (E × V) × (E × V) in 𝓝 (x,f x,0,0),
      Q p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    let l : Filter (M × M × (E × V) × (E × V)) := 𝓝 (x,f x,0,0)
    have h₁ : Tendsto (fun p => p.1) l (𝓝 x) := continuous_fst.tendsto _
    have h₂ : Tendsto (fun p => p.2.2.1) l (𝓝 0) := continuous_snd.snd.fst.tendsto _
    have h₃ : Tendsto (fun p => p.2.2.2) l (𝓝 0) := continuous_snd.snd.snd.tendsto _
    have h₄ := eval_center (B := B) h₁ h₂
    have h₅ := eval_center (B := B) h₁ h₃
    obtain ⟨δ,hδ,hc⟩ := G.transfer_slices P hi h x ht
    have h₆ := (tendsto_const_nhds (x := x)).dist h₄
    have h₇ := (tendsto_const_nhds (x := x)).dist h₅
    have hp := (dist_self x).trans_lt hδ
    filter_upwards [h₂.eventually (ball_mem_nhds _ hd),h₃.eventually (ball_mem_nhds _ hd),
      h₆.eventually_lt_const hp,h₇.eventually_lt_const hp,(h₁.dist h₄).eventually_lt_const hp,
      (h₄.dist h₅).eventually_lt_const hp] with a ha hb hp hq hy hz
    intro he
    have hh := hc _ _ _ hp hq hy hz
    rw [himage _ _ ha,himage _ _ hb] at hh
    exact hh he
  obtain ⟨R,hR,hc⟩ := uniform_blocks (g := f) (P := Q) hnear
  refine ⟨R,hR,fun y u v w hu hv hw => ?_⟩
  have hm (s : E) (hs : ‖s‖ < R) : (s,w) ∈ closedBall (0 : E × V) R := by
    rw [mem_closedBall,dist_zero_right,Prod.norm_def]
    exact max_le hs.le hw.le
  exact hc y _ ((dist_self _).trans_lt hR) _ (hm u hu) _ (hm v hv) rfl

end HolderChords

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

/-- The original one-center metric hypothesis suffices for all centers. -/
theorem Settings.uniform_horizontal (D : B.Settings) (G : B.HolderChords D.J) :
    B.UniformHorizontalMetric :=
  HolderChords.uniform_horizontal (H := D.frames) G B.stable_model.some D.inv D.metric

variable [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E]

/-- Ambient construction of frames for the stable model used in the
block criterion. No uniformity of the horizontal metric is postulated. -/
noncomputable def Settings.frameData (D : B.Settings) (G : B.HolderChords D.J)
    (hd : B.StrictTransitions) (hb : B.BorelGerm) : B.stable_model.some.FrameData :=
  B.stable_model.some.frameData (D.uniform_horizontal G) hd hb

end OneSided.BlockCharts
