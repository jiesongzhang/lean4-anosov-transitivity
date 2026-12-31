module

public import OneSided.FrameDifferential

/-!
# Joint continuity of the derivative under composition

At an exact step choose any frame above the intermediate point.
The lift estimate sends the first coordinate step to zero as all
the variables vary. In the chain rule the intermediate frame can
therefore vary as well. For continuity of the composite itself it
can simply be held fixed. No continuous section or compactness of
the space of frames is required.
-/

@[expose] public section

open Manifold Function Bundle Filter Topology Metric Set

namespace OneSided.FrameAtlas

variable {W H M T E V : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [MetricSpace T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : M ≃ₜ M} {F : FrameAtlas M T E V} {p q r : T}

omit [ChartedSpace H M] in
/-- Small steps tend to zero even when both frames are moving. -/
theorem step_tendsto (F : FrameAtlas M T E V) (he : g (F.π p) = F.π r) :
    Tendsto (fun y : (T × T) × E × V => F.step g y.1.1 y.1.2 y.2)
      (𝓝 ((p,r),0)) (𝓝 0) := by
  have hp : Tendsto (fun y : (T × T) × E × V => (y.1.1,y.2))
      (𝓝 ((p,r),0)) (𝓝 (p,0)) := (continuous_fst.fst.prodMk continuous_snd).tendsto _
  have hr : Tendsto (fun y : (T × T) × E × V => F.π y.1.2)
      (𝓝 ((p,r),0)) (𝓝 (F.π r)) := (F.proj.comp continuous_fst.snd).tendsto _
  have hdist := hr.dist ((g.continuous.tendsto _).comp ((F.at_zero p).comp hp))
  rw [he,dist_self] at hdist
  have hb := hdist.const_mul F.B
  rw [mul_zero] at hb
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [F.near he] with y hy
  exact F.lift _ _ hy

namespace Smooth

variable (h : F.Smooth I)
include h

/-- A pointwise chain rule at any input sufficiently small for recentering. -/
theorem D_trans_at {z : E × V} (hz : ‖z‖ < F.d)
    (hr : dist (F.π r) (g (F.φ p z)) < F.d)
    (hdg : DifferentiableAt ℝ (F.step g p r) z)
    (hdf : DifferentiableAt ℝ (F.step f r q) (F.step g p r z)) :
    F.D (g.trans f) p q z =
      (F.D f r q (F.step g p r z)).comp (F.D g p r z) := by
  have hc : ContinuousAt (fun u => dist (F.π r) (g (F.φ p u))) z :=
    continuousAt_const.dist (g.continuous.continuousAt.comp (h p z hz).contMDiffAt.continuousAt)
  have he : F.step (g.trans f) p q =ᶠ[𝓝 z] F.step f r q ∘ F.step g p r := by
    filter_upwards [hc.eventually (gt_mem_nhds hr)] with u hu
    change F.χ q (f (g (F.φ p u))) = F.χ q (f (F.φ r (F.χ r (g (F.φ p u)))))
    rw [F.right r _ hu]
  exact he.fderiv_eq.trans (fderiv_comp z hdf hdg)

/-- The derivative chain rule holds in a neighborhood of each exact
decomposition, with all three frames and the input allowed to vary. -/
theorem D_trans (hg : ContMDiff I I 1 g) (hf : ContMDiff I I 1 f)
    (he₁ : g (F.π p) = F.π r) (he₂ : f (F.π r) = F.π q) :
    ∀ᶠ w : ((T × T) × E × V) × T in 𝓝 (((p,q),0),r),
      F.D (g.trans f) w.1.1.1 w.1.1.2 w.1.2 =
        (F.D f w.2 w.1.1.2 (F.step g w.1.1.1 w.2 w.1.2)).comp
          (F.D g w.1.1.1 w.2 w.1.2) := by
  have h₁ : Tendsto (fun w : ((T × T) × E × V) × T => ((w.1.1.1,w.2),w.1.2))
      (𝓝 (((p,q),0),r)) (𝓝 ((p,r),0)) :=
    ((continuous_fst.fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd).tendsto _
  have h₂ : Tendsto (fun w : ((T × T) × E × V) × T =>
      ((w.2,w.1.1.2),F.step g w.1.1.1 w.2 w.1.2)) (𝓝 (((p,q),0),r)) (𝓝 ((r,q),0)) :=
    ((continuous_snd.prodMk continuous_fst.fst.snd).tendsto _).prodMk_nhds
      ((F.step_tendsto he₁).comp h₁)
  filter_upwards [h₁.eventually (F.near he₁),h₁.eventually (h.steps hg (p,r) he₁),
    h₂.eventually (h.steps hf (r,q) he₂),
    ((continuous_snd.tendsto _).comp h₁).eventually (ball_mem_nhds 0 F.radius)] with w hr hdg hdf hz
  exact h.D_trans_at (by simpa only [Function.comp_apply,mem_ball,dist_zero_right] using hz) hr hdg hdf

/-- The same chain rule on fixed frames, near the origin. -/
theorem D_trans_fixed (hg : ContMDiff I I 1 g) (hf : ContMDiff I I 1 f)
    (he₁ : g (F.π p) = F.π r) (he₂ : f (F.π r) = F.π q) :
    ∀ᶠ z in 𝓝 (0 : E × V), F.D (g.trans f) p q z =
      (F.D f r q (F.step g p r z)).comp (F.D g p r z) := by
  have ht : Tendsto (fun z : E × V => (((p,q),z),r)) (𝓝 0) (𝓝 (((p,q),0),r)) :=
    (tendsto_const_nhds.prodMk_nhds tendsto_id).prodMk_nhds tendsto_const_nhds
  exact ht.eventually (h.D_trans hg hf he₁ he₂)

/-- At an exact pair the intermediate coordinate is zero. -/
theorem D_trans_zero (hg : ContMDiff I I 1 g) (hf : ContMDiff I I 1 f)
    (he₁ : g (F.π p) = F.π r) (he₂ : f (F.π r) = F.π q) :
    F.D (g.trans f) p q 0 = (F.D f r q 0).comp (F.D g p r 0) := by
  have he := (h.D_trans_fixed hg hf he₁ he₂).self_of_nhds
  rwa [F.zero he₁] at he

/-- Joint continuity is stable under composition. One intermediate
frame over the limiting orbit point works for the full neighborhood. -/
theorem joint_trans (hg : ContMDiff I I 1 g) (hf : ContMDiff I I 1 f)
    (jg : F.Joint g) (jf : F.Joint f) : F.Joint (g.trans f) := by
  intro p q he
  obtain ⟨r,hr⟩ := F.onto (g (F.π p))
  have hq : f (F.π r) = F.π q := by rw [hr]; exact he
  have h₁ : Tendsto (fun y : (T × T) × E × V => ((y.1.1,r),y.2))
      (𝓝 ((p,q),0)) (𝓝 ((p,r),0)) :=
    ((continuous_fst.fst.prodMk continuous_const).prodMk continuous_snd).tendsto _
  have h₂ : Tendsto (fun y : (T × T) × E × V => ((r,y.1.2),F.step g y.1.1 r y.2))
      (𝓝 ((p,q),0)) (𝓝 ((r,q),0)) :=
    ((continuous_const.prodMk continuous_fst.snd).tendsto _).prodMk_nhds
      ((F.step_tendsto hr.symm).comp h₁)
  have hx : ContinuousAt (fun y : (T × T) × E × V => F.D g y.1.1 r y.2) ((p,q),0) :=
    (jg p r hr.symm).tendsto.comp h₁
  have hy : ContinuousAt (fun y : (T × T) × E × V =>
      F.D f r y.1.2 (F.step g y.1.1 r y.2)) ((p,q),0) := by
    unfold ContinuousAt
    simp only [F.zero hr.symm]
    exact (jf r q hq).tendsto.comp h₂
  have ht : Tendsto (fun y : (T × T) × E × V => (y,r))
      (𝓝 ((p,q),0)) (𝓝 (((p,q),0),r)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  exact (hy.clm_comp hx).congr_of_eventuallyEq (ht.eventually (h.D_trans hg hf hr.symm hq))

/-- The derivative of every positive iterate is jointly continuous
at the exact steps of that iterate. -/
theorem joint_power (hf : ContMDiff I I 1 f) (hj : F.Joint f) {N : ℕ} (hN : 0 < N) :
    F.Joint (power f N) := by
  induction N with
  | zero => exact (Nat.lt_irrefl _ hN).elim
  | succ n ih =>
    by_cases h₀ : n = 0
    · subst n
      rw [show power f 1 = f by ext x; rfl]
      exact hj
    have he : power f (n+1) = (power f n).trans f := by
      ext x
      exact iterate_succ_apply' (⇑f) n x
    rw [he]
    exact h.joint_trans (hf.iterate n) hf (ih (Nat.pos_of_ne_zero h₀)) hj

end Smooth
end OneSided.FrameAtlas
