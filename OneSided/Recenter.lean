module

public import OneSided.GraphTransition
public import OneSided.BlockChords

/-!
# Recentring stable chords by comparing two targets of the same transition

Use a horizontal vector of fixed small length at the predecessor.
The two output charts see the same endpoint. The ambient comparison
bounds the discrepancy by the distance of the centers to a positive
power, independently of the direction tested. The Taylor estimate
then identifies the two horizontal blocks up to an arbitrarily small
operator error. Applying this estimate to the actual preceding
displacement gives a bound relative to the length of the chord.
-/

@[expose] public section
open Function Filter Set Metric Topology
namespace OneSided.BlockCharts

variable {M E V : Type} [MetricSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {f : M ≃ₜ M} {B : BlockCharts f E V}
  {C : Cocycle (⇑f) E} {H : C.StepCharts}

namespace TransitionBounds

theorem horizontal {R ε : ℝ} (h : B.TransitionBounds R ε)
    (a x : M) (hx : dist (f a) x < R) (z) (hz : z ∈ closedBall (0 : E × V) R) :
    dist ((B.ψ a x z).1 - (B.ψ a x 0).1) (B.P a x z.1) ≤ ε * ‖z‖ := by
  have hu := h.error a x hx z hz 0 (mem_closedBall_self h.pos.le)
  rw [Prod.fst_zero,sub_zero,dist_zero_right] at hu
  rw [dist_eq_norm]
  exact (norm_fst_le _).trans hu

variable [CompactSpace M]

theorem outputs {R ε r : ℝ} (h : B.TransitionBounds R ε) (hr : 0 < r) :
    ∃ t > (0 : ℝ), t ≤ R ∧ ∀ a x, dist (f a) x ≤ t → ∀ z, ‖z‖ ≤ t →
      B.φ x (B.ψ a x z) = f (B.φ a z) ∧ ‖B.ψ a x z‖ ≤ r := by
  obtain ⟨d,hd,hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous)
    (min B.ρ (min R r/B.B)/2) (half_pos (lt_min B.pos (div_pos (lt_min h.pos hr) B.posB)))
  let u := min B.ρ (min R r/B.B)
  have hp : 0 < u := lt_min B.pos (div_pos (lt_min h.pos hr) B.posB)
  let t := min R (min u (d/B.A))/2
  have ht : 0 < t := half_pos (lt_min h.pos (lt_min hp (div_pos hd B.posA)))
  have ht' : t < min R (min u (d/B.A)) :=
    half_lt_self (lt_min h.pos (lt_min hp (div_pos hd B.posA)))
  obtain ⟨ht₁,ht₂⟩ := lt_min_iff.mp ht'
  refine ⟨t,ht,ht₁.le,fun a x hx z hz => ?_⟩
  have hm : z ∈ closedBall 0 R := mem_closedBall.mpr
    ((dist_zero_right _).trans_le (hz.trans ht₁.le))
  have hh := h.chart a _ hm 0 (mem_closedBall_self h.pos.le)
  rw [B.center,dist_zero_right,dist_comm] at hh
  have hd' := hu (hh.trans_lt ((mul_comm _ _).trans_lt ((lt_div_iff₀ B.posA).mp
    (hz.trans_lt (lt_min_iff.mp ht₂).2))))
  have hx' : dist x (f (B.φ a z)) < u := by
    rw [dist_comm] at hx
    have hb : t ≤ u/2 := div_le_div_of_nonneg_right
      ((min_le_right _ _).trans (min_le_left _ _)) zero_le_two
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt
      (hx.trans hb) hd').trans_eq (add_halves _))
  obtain ⟨hu₁,hu₂⟩ := lt_min_iff.mp hx'
  obtain ⟨w,hw,hb⟩ := B.lift _ _ hu₁
  have hw' := hb.trans ((mul_comm _ _).trans_le ((lt_div_iff₀ B.posB).mp hu₂).le)
  have he := (h.step a x (hx.trans_lt ht₁) _ hm w
    (mem_closedBall.mpr ((dist_zero_right _).trans_le (hw'.trans (min_le_left _ _))))).mp hw.symm
  rw [he]
  exact ⟨hw,hw'.trans (min_le_right _ _)⟩

end TransitionBounds

namespace HolderChords

variable (G : B.HolderChords H.J)

private theorem test_alignment {R ε t : ℝ} (h : B.TransitionBounds R ε)
    (ht : t ≤ R)
    (hs : ∀ a x, dist (f a) x ≤ t → ∀ z, ‖z‖ ≤ t →
      B.φ x (B.ψ a x z) = f (B.φ a z) ∧ ‖B.ψ a x z‖ ≤ G.r)
    (a x : M) (hx : dist (f a) x < t) (hx' : dist x (f a) < G.r)
    (v : E) (hv : ‖v‖ = t) :
    dist (B.stable a v) (H.identify x (f a) (B.P a x v)) ≤
      ε * t + (G.K * dist x (f a) ^ G.α + G.K * dist x (f a) ^ G.α) + ε * t := by
  have hp := dist_nonneg.trans_lt hx
  have hv' : ‖(v,(0 : V))‖ = t := by
    rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),hv]
  let I := H.identify x (f a)
  have hc (z : E × V) (hz : ‖z‖ ≤ t) :
      dist (B.ψ a (f a) z).1 (I (B.ψ a x z).1) ≤ G.K * dist x (f a) ^ G.α := by
    obtain ⟨he,hb⟩ := hs a x hx.le z hz
    obtain ⟨he',hb'⟩ := hs a _ ((dist_self _).trans_le hp.le) z hz
    have h' := G.compare x (f a) _ _ hb hb' hx'
    rwa [he,he',dist_self,add_zero] at h'
  let z : E × V := (v,0)
  let d (y : M) := (B.ψ a y z).1 - (B.ψ a y 0).1
  have hm : z ∈ closedBall 0 R := mem_closedBall.mpr
    ((dist_zero_right _).trans_le (hv'.trans_le ht))
  have h₁ := h.horizontal a (f a) ((dist_self _).trans_lt h.pos) z hm
  have h₂ := h.horizontal a x (hx.trans_le ht) z hm
  rw [show ‖z‖ = t from hv'] at h₁ h₂
  apply (dist_triangle _ (I (d x)) _).trans
  refine add_le_add ((dist_triangle _ (d (f a)) _).trans ?_) ?_
  · refine add_le_add ((dist_comm _ _).trans_le h₁) ?_
    unfold d
    rw [map_sub]
    exact (dist_sub_sub_le _ _ _ _).trans
      (add_le_add (hc _ hv'.le) (hc _ (norm_zero.trans_le hp.le)))
  · change dist (I (d x)) (I (B.P a x v)) ≤ _
    rw [I.isometry.dist_eq]
    exact h₂

variable [CompactSpace M]

include G in
/-- Alignment of the horizontal blocks from a Hölder bound on ambient
positions. No regularity of the blocks in the two centers is assumed. -/
theorem alignment {ε : ℝ} (hε : 0 < ε) :
    ∃ r > (0 : ℝ), ∀ a x, dist (f a) x < r → ∀ v : E,
      dist (B.stable a v) (H.identify x (f a) (B.P a x v)) ≤ ε * ‖v‖ := by
  obtain ⟨R,h⟩ := B.transition_bounds (show 0 < ε/4 by positivity)
  obtain ⟨t,ht,ht',hs⟩ := h.outputs G.radius
  have hlim : Tendsto (fun s : ℝ => G.K * s ^ G.α) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using
      ((show Tendsto (fun s : ℝ => s) (𝓝 0) (𝓝 0) from tendsto_id).rpow_const_nhds_zero G.positive).const_mul G.K
  obtain ⟨δ,hδ,hc⟩ := Metric.eventually_nhds_iff.mp (hlim.eventually_lt_const
    (show 0 < ε/4*t by positivity))
  refine ⟨min δ (min t G.r),lt_min hδ (lt_min ht G.radius),fun a x hx v => ?_⟩
  obtain ⟨hx₁,hx₂⟩ := lt_min_iff.mp hx
  obtain ⟨hx₃,hx₄⟩ := lt_min_iff.mp hx₂
  rw [dist_comm] at hx₁ hx₄
  have hb := hc (y := dist x (f a)) (by rwa [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg])
  by_cases hv : v = 0
  · simp [hv]
  have hp := norm_pos_iff.mpr hv
  let c := t / ‖v‖
  have hc' : 0 < c := div_pos ht hp
  have hv' : ‖c • v‖ = t := by rw [norm_smul_of_nonneg hc'.le,div_mul_cancel₀ _ hp.ne']
  have hu := G.test_alignment h ht' hs a x hx₃ hx₄ (c • v) hv'
  apply le_of_mul_le_mul_left _ hc'
  rw [mul_left_comm c ε,show c * ‖v‖ = t from div_mul_cancel₀ _ hp.ne']
  rw [map_smul,map_smul,map_smul,dist_eq_norm,← smul_sub,norm_smul_of_nonneg hc'.le,
    ← dist_eq_norm] at hu
  linarith only [hu,hb]

omit [CompactSpace M] in
private theorem apply_alignment {R ε : ℝ} (h : B.TransitionBounds R ε)
    {a x : M} (hx : dist (f a) x < R)
    (hal : ∀ v : E, dist (B.stable a v) (H.identify x (f a) (B.P a x v)) ≤ ε * ‖v‖)
    (he : 0 < ε) {z : E × V} (hz : z ∈ closedBall 0 R) :
    dist ((B.ψ a (f a) z).1 - (B.ψ a (f a) 0).1) (H.identify x (f a)
      ((B.ψ a x z).1 - (B.ψ a x 0).1)) ≤ 3 * ε * ‖z‖ := by
  have h₁ := h.horizontal a (f a) ((dist_self _).trans_lt h.pos) z hz
  have h₂ := h.horizontal a x hx z hz
  have h₃ := (hal z.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le z) he.le)
  apply (dist_triangle _ (B.stable a z.1) _).trans
  apply (add_le_add h₁ ((dist_triangle _ (H.identify x (f a) (B.P a x z.1)) _).trans
    (add_le_add h₃ ?_))).trans
  · exact le_of_eq (show ε * ‖z‖ + (ε * ‖z‖ + ε * ‖z‖) = _ by ring)
  · rw [(H.identify x (f a)).isometry.dist_eq,dist_comm]
    exact h₂

include G in
/-- Recentring for arbitrary short ambient displacements, before
restricting to the stable leaves. -/
theorem uniform_recenter (P : B.StableModel) (hi : LocallyLipschitz f.symm)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ x p q, dist x p < δ → dist p q < δ →
      dist (P.coord p q).1 (H.identify x p ((P.coord x q).1 - (P.coord x p).1))
        ≤ ε * dist p q := by
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    isCompact_univ hi.locallyLipschitzOn
  let L := max 1 (K : ℝ)
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  let e := ε / (3 * B.B * L)
  have he : 0 < e := div_pos hε (mul_pos (mul_pos (by norm_num) B.posB) hL)
  obtain ⟨R,h⟩ := B.transition_bounds he
  obtain ⟨d,hd,ha⟩ := G.alignment he
  obtain ⟨u,hu,hl⟩ := P.coord_small h.pos
  let δ := min (min R d) (min (u/2) (u/L))
  refine ⟨δ,lt_min (lt_min h.pos hd) (lt_min (half_pos hu) (div_pos hu hL)),
    fun x p q hp hq => ?_⟩
  obtain ⟨hp₁,hp₂⟩ := lt_min_iff.mp (lt_min_iff.mp hp).1
  have hp₃ := (lt_min_iff.mp (lt_min_iff.mp hp).2).1
  obtain ⟨hq₁,hq₂⟩ := lt_min_iff.mp (lt_min_iff.mp hq).2
  let a := f.symm p
  let b := f.symm q
  have hab : dist a b ≤ L * dist p q :=
    ((lipschitzOnWith_univ.mp hK).dist_le_mul p q).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  obtain ⟨e₁,h₁,m₁⟩ := hl a b (hab.trans_lt
    ((mul_comm _ _).trans_lt ((lt_div_iff₀ hL).mp hq₂)))
  obtain ⟨e₂,_,m₂⟩ := hl p q (hq₁.trans (half_lt_self hu))
  obtain ⟨e₃,_,m₃⟩ := hl x p (hp₃.trans (half_lt_self hu))
  obtain ⟨e₄,_,m₄⟩ := hl x q
    ((dist_triangle _ p _).trans_lt ((add_lt_add hp₃ hq₁).trans_eq (add_halves _)))
  have hx : dist (f a) x < R := by rw [show f a = p from f.apply_symm_apply _,dist_comm]; exact hp₁
  have hx' : dist (f a) x < d := by rw [show f a = p from f.apply_symm_apply _,dist_comm]; exact hp₂
  have hc := apply_alignment h hx (ha a x hx') he m₁
  have hf : f a = p := f.apply_symm_apply _
  have hf' : f b = q := f.apply_symm_apply _
  have h₀ := mem_closedBall_self (x := (0 : E × V)) h.pos.le
  rw [hf] at hc
  have hstep := h.step a p (by rw [hf,dist_self]; exact h.pos)
  rw [(hstep _ m₁ _ m₂).mp (by rw [e₁,hf',e₂]),
    (hstep _ h₀ _ h₀).mp (by rw [B.center,hf,B.center]),Prod.fst_zero,sub_zero,
    (h.step a x hx _ m₁ _ m₄).mp (by rw [e₁,hf',e₄]),
    (h.step a x hx _ h₀ _ m₃).mp (by rw [B.center,hf,e₃])] at hc
  apply hc.trans
  apply (mul_le_mul_of_nonneg_left
    (h₁.trans (mul_le_mul_of_nonneg_left hab B.posB.le)) (by positivity : 0 ≤ 3*e)).trans
  have he' : e * (3 * B.B * L) = ε :=
    div_mul_cancel₀ _ (mul_pos (mul_pos (by norm_num) B.posB) hL).ne'
  rw [show 3 * e * (B.B * (L * dist p q)) = (e * (3 * B.B * L)) * dist p q by ring,he']

omit [CompactSpace M] in
private theorem absorb {u v : E} {ε : ℝ} (hε : 0 < ε) (I : E ≃ₗᵢ[ℝ] E)
    (h : dist u (I v) ≤ min (1/2) (ε/2) * ‖u‖) :
    dist u (I v) ≤ ε * ‖v‖ := by
  have h₁ := h.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))
  have h₂ := h.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))
  have h₃ := dist_triangle u (I v) 0
  rw [dist_zero_right,dist_zero_right,I.norm_map] at h₃
  have h₄ : ‖u‖ ≤ 2 * ‖v‖ := by linarith only [h₁,h₃]
  linarith only [h₂,mul_le_mul_of_nonneg_left h₄ hε.le]

include G in
/-- The recentering hypothesis for every short-chord model built from
the horizontal coordinates. -/
theorem recenter (P : B.StableModel) (hi : LocallyLipschitz f.symm)
    {N : ℕ} {A : PathAtlas (power f N)} (W : H.Chords A)
    (hv : ∀ x z, W.v x z = (P.coord x z).1) : W.Recenter := by
  intro x ε hε
  have hK := zero_lt_one.trans_le W.bound
  let c := min (1/2) (ε/2)
  have hc : 0 < c := lt_min (by norm_num) (half_pos hε)
  obtain ⟨δ,hδ,h⟩ := G.uniform_recenter P hi (div_pos hc hK)
  have h₁ := ((continuous_const (y := x)).dist continuous_fst).tendsto (x,x)
  have h₂ := (continuous_fst.dist continuous_snd).tendsto (x,x)
  filter_upwards [h₁.eventually_lt_const ((dist_self x).trans_lt hδ),
    h₂.eventually_lt_const ((dist_self x).trans_lt hδ)] with p hp hq
  intro hz
  apply absorb hε
  apply le_trans _ (show c/W.K * (W.K * ‖W.v p.1 p.2‖) ≤ c * ‖W.v p.1 p.2‖ by
    rw [← mul_assoc,div_mul_cancel₀ _ hK.ne'])
  apply le_trans _ (mul_le_mul_of_nonneg_left (W.lower _ _ hz) (div_pos hc hK).le)
  rw [hv,hv,hv]
  exact h x p.1 p.2 hp hq

end HolderChords

/-- Specialization to the chosen atlas and its canonical chords. -/
theorem Settings.chords_recenter [CompactSpace M] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ V] (D : B.Settings) (G : B.HolderChords D.J) :
    (D.chords G).Recenter :=
  HolderChords.recenter (H := D.frames) G B.stable_model.some D.inv (D.chords G)
    (D.chords_apply G)

end OneSided.BlockCharts
