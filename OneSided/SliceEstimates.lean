module

public import OneSided.Recenter

/-!
# Comparing horizontal slices in nearby charts

At the predecessor of one endpoint, a chord which looks horizontal
in one target must have a small vertical component. A uniform upper
bound on the vertical blocks makes it almost horizontal in every
nearby target. The horizontal lengths also agree to first order.
-/

@[expose] public section
open Function Filter Set Metric Topology
open scoped NNReal
namespace OneSided.BlockCharts

variable {M E V : Type} [MetricSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {f : M ≃ₜ M} {B : BlockCharts f E V}

theorem TransitionBounds.vertical {R ε : ℝ} (h : B.TransitionBounds R ε)
    (a x : M) (hx : dist (f a) x < R) (z) (hz : z ∈ closedBall (0 : E × V) R) :
    dist ((B.ψ a x z).2 - (B.ψ a x 0).2) (B.Q a x z.2) ≤ ε * ‖z‖ := by
  have hu := h.error a x hx z hz 0 (mem_closedBall_self h.pos.le)
  rw [Prod.snd_zero,sub_zero,dist_zero_right] at hu
  rw [dist_eq_norm]
  exact (norm_snd_le _).trans hu

variable [CompactSpace M]

/-- The vertical blocks for small jumps are bounded in both directions.
The upper bound follows by testing small vertical vectors of fixed
length, using the lift at the target to bound the nonlinear terms. -/
theorem vertical_control (B : BlockCharts f E V) :
    ∃ d K : ℝ, 0 < d ∧ 0 < K ∧ ∀ a x, dist (f a) x < d → ∀ v : V,
      ‖v‖ ≤ ‖B.Q a x v‖ ∧ ‖B.Q a x v‖ ≤ K * ‖v‖ := by
  obtain ⟨R,h⟩ := B.transition_bounds zero_lt_one
  obtain ⟨t,ht,ht',hs⟩ := h.outputs zero_lt_one
  obtain ⟨u,hu,hu'⟩ := uniform_blocks (g := f)
    (P := fun a x (_ _ : E × V) => ‖(B.Q a x).symm.toContinuousLinearMap‖ ≤ B.a)
    (fun a => (B.germ a).mono fun _ hg => hg.2.1)
  refine ⟨min t u,(2+t)/t,lt_min ht hu,by positivity,fun a x hx v => ?_⟩
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hx
  constructor
  · have ha : (B.a : ℝ) ≤ 1 :=
      NNReal.coe_le_one.mpr ((le_add_of_nonneg_right B.tolerance.le).trans B.lt.le)
    have h₃ := (hu' a x h₂ _ (mem_closedBall_self hu.le) _ (mem_closedBall_self hu.le)).trans ha
    have hv := (B.Q a x).symm.toContinuousLinearMap.le_opNorm (B.Q a x v)
    rw [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply] at hv
    exact hv.trans (mul_le_of_le_one_left (norm_nonneg _) h₃)
  by_cases hv : v = 0
  · simp [hv]
  have hp := norm_pos_iff.mpr hv
  let c := t / ‖v‖
  have hc : 0 < c := div_pos ht hp
  let z : E × V := (0,c • v)
  have hz : ‖z‖ = t := by
    rw [show z = (0,c • v) from rfl,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),
      norm_smul_of_nonneg hc.le,div_mul_cancel₀ _ hp.ne']
  have he := h.vertical a x (h₁.trans_le ht') z
    (mem_closedBall.mpr ((dist_zero_right _).trans_le (hz.trans_le ht')))
  rw [hz,one_mul] at he
  have hb : ‖(B.ψ a x z).2 - (B.ψ a x 0).2‖ ≤ 2 := by
    apply (norm_sub_le _ _).trans
    have hz' := (norm_snd_le _).trans (hs a x h₁.le z hz.le).2
    have h₀ := (norm_snd_le _).trans (hs a x h₁.le 0 (norm_zero.trans_le ht.le)).2
    linarith only [hz',h₀]
  have hq : ‖B.Q a x (c • v)‖ ≤ 2 + t := by
    rw [dist_eq_norm] at he
    exact (norm_le_insert _ _).trans (add_le_add hb he)
  rw [map_smul,norm_smul_of_nonneg hc.le] at hq
  apply le_of_mul_le_mul_left _ hc
  rw [mul_left_comm c,show c * ‖v‖ = t from div_mul_cancel₀ _ hp.ne',div_mul_cancel₀ _ ht.ne']
  exact hq

namespace StableModel

variable (P : B.StableModel)

/-- The lift of a sufficiently small chart value is its original
coordinate, independent of the choice used to construct the lift. -/
theorem coord_image :
    ∃ d > (0 : ℝ), ∀ x z, z ∈ ball (0 : E × V) d → P.coord x (B.φ x z) = z := by
  obtain ⟨R,h⟩ := B.transition_bounds zero_lt_one
  obtain ⟨u,hu,hl⟩ := P.coord_small h.pos
  refine ⟨min R (min R u / B.A),lt_min h.pos (div_pos (lt_min h.pos hu) B.posA),
    fun x z hz => ?_⟩
  obtain ⟨hz₁,hz₂⟩ := lt_min_iff.mp (mem_ball.mp hz)
  have hm := mem_closedBall.mpr hz₁.le
  have hh := h.chart x z hm 0 (mem_closedBall_self h.pos.le)
  rw [B.center] at hh
  have hs := hh.trans_lt ((mul_comm _ _).trans_lt ((lt_div_iff₀ B.posA).mp hz₂))
  obtain ⟨hs₁,hs₂⟩ := lt_min_iff.mp hs
  obtain ⟨he,_,he'⟩ := hl x (B.φ x z) ((dist_comm _ _).trans_lt hs₂)
  have hs' := h.step (f.symm (B.φ x z)) x (by rw [f.apply_symm_apply]; exact hs₁)
    0 (mem_closedBall_self h.pos.le)
  exact ((hs' _ he').mp (by rw [B.center,f.apply_symm_apply,he])).symm.trans
    ((hs' _ hm).mp (by rw [B.center,f.apply_symm_apply]))

/-- A horizontal chord in one target chart is almost horizontal
in every nearby chart, relative to the actual ambient chord length. -/
theorem vertical_transfer (hi : LocallyLipschitz f.symm) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ x y p q, dist x p < δ → dist y p < δ → dist p q < δ →
      (P.coord y p).2 = (P.coord y q).2 →
      dist (P.coord x q).2 (P.coord x p).2 ≤ ε * dist p q := by
  obtain ⟨H,hH⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    isCompact_univ hi.locallyLipschitzOn
  let L := max 1 (H : ℝ)
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨d,K,hd,hK,hb⟩ := B.vertical_control
  have hpos : 0 < (1+K) * B.B * L := mul_pos (mul_pos (by positivity) B.posB) hL
  let e := ε / ((1+K) * B.B * L)
  have he : 0 < e := div_pos hε hpos
  obtain ⟨R,h⟩ := B.transition_bounds he
  obtain ⟨u,hu,hl⟩ := P.coord_small h.pos
  let δ := min (min R d) (min (u/2) (u/L))
  refine ⟨δ,lt_min (lt_min h.pos hd) (lt_min (half_pos hu) (div_pos hu hL)),
    fun x y p q hx hy hq hv => ?_⟩
  obtain ⟨hq₁,hq₂⟩ := lt_min_iff.mp (lt_min_iff.mp hq).2
  let a := f.symm p
  let b := f.symm q
  let z := P.coord a b
  have hab : dist a b ≤ L * dist p q :=
    ((lipschitzOnWith_univ.mp hH).dist_le_mul p q).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  obtain ⟨ez,hz,mz⟩ := hl a b (hab.trans_lt
    ((mul_comm _ _).trans_lt ((lt_div_iff₀ hL).mp hq₂)))
  have hf : f a = p := f.apply_symm_apply _
  have hf' : f b = q := f.apply_symm_apply _
  have estimate (w : M) (hw : dist w p < δ) :
      dist (f a) w < d ∧
      dist ((P.coord w q).2 - (P.coord w p).2) (B.Q a w z.2) ≤ e * ‖z‖ := by
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (lt_min_iff.mp hw).1
    have h₃ := (lt_min_iff.mp (lt_min_iff.mp hw).2).1
    obtain ⟨h₄,_,m₄⟩ := hl w p (h₃.trans (half_lt_self hu))
    obtain ⟨h₅,_,m₅⟩ := hl w q
      ((dist_triangle _ p _).trans_lt ((add_lt_add h₃ hq₁).trans_eq (add_halves _)))
    have h₆ : dist (f a) w < R := by rw [hf,dist_comm]; exact h₁
    have h₇ := h.vertical a w h₆ z mz
    have h₈ := h.step a w h₆
    rw [(h₈ z mz _ m₅).mp (by unfold z; rw [ez,hf',h₅]),
      (h₈ _ (mem_closedBall_self h.pos.le) _ m₄).mp (by rw [B.center,hf,h₄])] at h₇
    exact ⟨by rw [hf,dist_comm]; exact h₂,h₇⟩
  obtain ⟨hx₁,hx₂⟩ := estimate x hx
  obtain ⟨hy₁,hy₂⟩ := estimate y hy
  rw [hv,sub_self,dist_zero_left] at hy₂
  have hz' := (hb a y hy₁ z.2).1.trans hy₂
  have hu' := (hb a x hx₁ z.2).2.trans (mul_le_mul_of_nonneg_left hz' hK.le)
  rw [dist_eq_norm] at hx₂ ⊢
  apply ((norm_le_norm_add_norm_sub' _ _).trans (add_le_add hu' hx₂)).trans
  have hv' : ‖z‖ ≤ B.B * (L * dist p q) :=
    hz.trans (mul_le_mul_of_nonneg_left hab B.posB.le)
  rw [show K * (e * ‖z‖) + e * ‖z‖ = (1+K) * e * ‖z‖ by ring]
  apply (mul_le_mul_of_nonneg_left hv' (by positivity : 0 ≤ (1+K)*e)).trans
  rw [show (1+K) * e * (B.B * (L * dist p q)) =
    e * ((1+K) * B.B * L) * dist p q by ring,div_mul_cancel₀ _ hpos.ne']

end StableModel

namespace HolderChords

variable {C : Cocycle (⇑f) E} {H : C.StepCharts} (G : B.HolderChords H.J)

include G in
/-- Horizontal lengths have arbitrarily small relative discrepancy
in two nearby charts, including at non-horizontal displacements. -/
theorem horizontal_transfer (P : B.StableModel)
    (hi : LocallyLipschitz f.symm) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ x y p q, dist x p < δ → dist y p < δ → dist p q < δ →
      |dist (P.coord x p).1 (P.coord x q).1 - dist (P.coord y p).1 (P.coord y q).1| ≤
        ε * dist p q := by
  obtain ⟨δ,hδ,h⟩ := G.uniform_recenter P hi (half_pos hε)
  refine ⟨δ,hδ,fun x y p q hx hy hq => ?_⟩
  have hb (u : M) (hu : dist u p < δ) :
      dist ‖(P.coord p q).1‖ (dist (P.coord u p).1 (P.coord u q).1) ≤ ε/2 * dist p q := by
    have h' := h u p q hu hq
    rw [dist_eq_norm] at h'
    have hc := (dist_norm_norm_le _ _).trans h'
    rwa [LinearIsometryEquiv.norm_map,← dist_eq_norm,dist_comm (P.coord u q).1] at hc
  rw [← Real.dist_eq]
  exact (dist_triangle_left _ _ _).trans ((add_le_add (hb x hx) (hb y hy)).trans_eq
    (by rw [← add_mul,add_halves]))

end HolderChords
end OneSided.BlockCharts
