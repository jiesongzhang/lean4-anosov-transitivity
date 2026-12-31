module

public import OneSided.SlideExtension
public import OneSided.Continuation
public import OneSided.IntrinsicBack

/-!
# Bounds on the tracks and on terminal chords

The transported path need not have a Lipschitz parametrization. A small
piece of the center path bounds the ambient diameter of the corresponding
piece of the track. Connectedness then keeps it on one unstable sheet.
The same argument in the other time direction controls terminal chords
of a small pulled-back source set.
-/

@[expose] public section
open Function Metric Set
namespace OneSided.SlidePrefix

variable {M : Type} [MetricSpace M] [CompactSpace M] {g : M ≃ₜ M}
  {A : PathAtlas g} {U : PathAtlas g.symm} {y p : M} {r T : ℝ}
  {c : CenterArc U y p} {h : SlideMap A y c.β}
  {θ H : ℝ} {m : ℕ}

theorem track_piece (Q : SlidePrefix A U y c.β r T h) (B : LocalRectangle A U)
    (hθ : A.θ ≤ θ) (hH : U.H ≤ H)
    (hfit : ∀ t ∈ Icc 0 T, ∀ z ∈ closedBall (OrbitLeaf.center A y) r,
      θ ^ m * dist (h t z) (OrbitLeaf.center A (c.β t)) ≤ B.stepSize)
    {z : OrbitLeaf A y} (hz : z ∈ closedBall (OrbitLeaf.center A y) r)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (hs' : (t-s)*H^m ≤ B.stepSize) :
    Reach g.symm U.θ 1 (g^[m] (h s z).pt) (g^[m] (h t z).pt) ∧
    g^[m] (h t z).pt ∈ orbitCore g.symm U.γ (g^[m] (h s z).pt) := by
  let f (v : ℝ) := g^[m] (h v z).pt
  have emb : Icc s t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc hs ht
  have hf : ContinuousOn f (Icc s t) :=
    (g.continuous.iterate m).comp_continuousOn ((Q.track hz).mono emb)
  have hs₀ : s ∈ Icc s t := left_mem_Icc.mpr hst
  have ha (v : ℝ) (hv : v ∈ Icc s t) : dist (f v) (g^[m] (c.β v)) ≤ B.stepSize :=
    (((h v z).reach_dist (OrbitLeaf.center A (c.β v))).estimate m).trans
      ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ A.nonneg hθ m) dist_nonneg).trans
        (hfit v (emb hv) z hz))
  have hd (v : ℝ) (hv : v ∈ Icc s t) : dist (f v) (f s) ≤ U.window := by
    have hc := (c.forward hH hv.1
      ((mul_le_mul_of_nonneg_right (sub_le_sub hv.2 le_rfl)
        (pow_nonneg ((zero_le_one.trans U.H_ge).trans hH) m)).trans hs')).symm.lower
    apply (dist_triangle _ (g^[m] (c.β v)) _).trans
    apply (add_le_add (ha v hv) ((dist_triangle _ (g^[m] (c.β s)) _).trans
      (add_le_add hc ((dist_comm _ _).le.trans (ha s hs₀))))).trans
    linarith only [B.step_window]
  obtain ⟨K,hK⟩ := Q.unstable
  have h₀ := hK s (emb hs₀) z hz
  have hb (v : ℝ) (hv : v ∈ Icc s t) :
      Reach g.symm U.θ (U.H^m * (K+K)) (f s) (f v) :=
    U.pull_reach m (h₀.symm.join (hK v (emb hv) z hz) U.nonneg h₀.nonneg h₀.nonneg)
  exact ⟨U.short_of_preconnected isPreconnected_Icc hf hs₀ hd hb t (right_mem_Icc.mpr hst),
    U.core_of_preconnected isPreconnected_Icc hf hs₀
      (fun v hv => (hd v hv).trans (min_le_left _ _)) hb t (right_mem_Icc.mpr hst)⟩

/-- The witnesses to BoxTrace can be taken in the ambient metric at
every time. The proof of contraction uses the intrinsic track bound. -/
theorem boxTrace (Q : SlidePrefix A U y c.β r T h) (B : LocalRectangle A U)
    (hθ : A.θ ≤ θ) (hu : U.θ ≤ θ) (hH : U.H ≤ H) {K : ℝ} (hK : 1 ≤ K)
    (hfit : ∀ t ∈ Icc 0 T, ∀ z ∈ closedBall (OrbitLeaf.center A y) r,
      θ ^ m * dist (h t z) (OrbitLeaf.center A (c.β t)) ≤ B.stepSize)
    (j : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) {z : OrbitLeaf A y}
    (hz : z ∈ closedBall (OrbitLeaf.center A y) r) :
    BoxTrace θ H K B.stepSize t m j
      (dist (g.symm^[j] z.pt) (g.symm^[j] (h t z).pt)) := by
  let f (s : ℝ) := g^[m] (h s z).pt
  let v (k : ℕ) (s : ℝ) := g.symm^[k] (f s)
  have e (s : ℝ) : v (m+j) s = g.symm^[j] (h s z).pt := by
    dsimp only [v,f]
    rw [add_comm,iterate_add_apply,(show LeftInverse (⇑g.symm) (⇑g) from g.left_inv).iterate m]
  refine ⟨fun _ => M,fun _ => inferInstance,v,?_,?_,?_⟩
  · change _ ≤ dist (v (m+j) 0) (v (m+j) t)
    rw [e,e,Q.origin _ hz]
  · intro a b ha hab hb hstep
    exact (Q.track_piece B hθ hH hfit hz ha hab (hb.trans ht.2) hstep).1.lower.trans hK
  · intro k _ a b ha hab hb hstep
    have core : f b ∈ orbitCore g.symm U.γ (f a) :=
      (Q.track_piece B hθ hH hfit hz ha hab (hb.trans ht.2) hstep).2
    have hcore : v k b ∈ orbitCore g.symm U.γ (v k a) := by
      intro n
      simpa only [v,iterate_add_apply] using core (n+k)
    have hctr := U.contract _ _ _ (U.core_center _) hcore 1
    change dist (v (k+1) a) (v (k+1) b) ≤ θ * dist (v k a) (v k b)
    simpa only [v,iterate_succ_apply',iterate_zero_apply,iterate_one,pow_one] using hctr.trans
      (mul_le_mul_of_nonneg_right (show U.θ^1 ≤ θ by rwa [pow_one]) dist_nonneg)

/-- A connected patch lying in the small source ball at the terminal
time has a short image chord. No target diameter bound is assumed. -/
theorem terminal_box (Q : SlidePrefix A U y c.β r T h)
    {t : ℝ} (ht : t ∈ Icc 0 T) {j : ℕ} {η scale : ℝ}
    (hη : 2*η + scale ≤ A.window)
    (hshort : ∀ z ∈ closedBall (OrbitLeaf.center A y) r,
      dist (g.symm^[j] z.pt) (g.symm^[j] (h t z).pt) < η)
    {s : Set (OrbitLeaf A y)} (hs : s ⊆ closedBall (OrbitLeaf.center A y) r)
    (hc : IsPreconnected s) {x : OrbitLeaf A y} (hx : x ∈ s)
    (hfit : MapsTo (OrbitLeaf.back A y j) s (closedBall (OrbitLeaf.back A y j x) scale)) :
    ∀ w ∈ s, dist (h t w) (h t x) ≤ 1 := by
  let f (w : OrbitLeaf A y) := g.symm^[j] (h t w).pt
  have hf : ContinuousOn f s :=
    (g.symm.continuous.iterate j).comp_continuousOn ((Q.at_time ht).mono hs)
  have hd (w : OrbitLeaf A y) (hw : w ∈ s) : dist (f w) (f x) ≤ A.window := by
    have hb := ((OrbitLeaf.back A y j w).ambient_le (OrbitLeaf.back A y j x)).trans
      (mem_closedBall.mp (hfit hw))
    rw [OrbitLeaf.back_pt,OrbitLeaf.back_pt] at hb
    apply (dist_triangle _ (g.symm^[j] w.pt) _).trans
    apply (add_le_add ((dist_comm _ _).le.trans (hshort _ (hs hw)).le)
      ((dist_triangle _ (g.symm^[j] x.pt) _).trans (add_le_add hb (hshort _ (hs hx)).le))).trans
    linarith only [hη]
  obtain ⟨L,hL⟩ := Q.stable
  have hreach (w : OrbitLeaf A y) (hw : w ∈ s) :
      Reach g A.θ L (h t w).pt (c.β t) :=
    ((h t w).reach_dist (OrbitLeaf.center A (c.β t))).mono A.nonneg (hL t ht w (hs hw))
  have hb (w : OrbitLeaf A y) (hw : w ∈ s) :
      Reach g A.θ (A.H ^ j * (L + L)) (f x) (f w) :=
    A.pull_reach j ((hreach _ hx).join (hreach _ hw).symm A.nonneg
      (hreach _ hx).nonneg (hreach _ hw).nonneg)
  intro w hw
  have ha := A.push_le j (A.short_of_preconnected hc hf hx hd hb w hw).symm
  unfold f at ha
  have he := (show LeftInverse (⇑g) (⇑g.symm) from g.right_inv).iterate j
  rw [he,he] at ha
  exact OrbitLeaf.dist_le _ _ ha

end OneSided.SlidePrefix
