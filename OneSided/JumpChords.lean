module

public import OneSided.ChartLower
public import OneSided.Recenter
public import OneSided.HorizontalProbes

/-!
# Horizontal comparisons from zero-input jumps

The only comparison between different chart labels in the input
uses the horizontal part of the transition at zero. This compares
representatives of one common point. A fixed horizontal test vector
then proves continuity of the stable matrices in the moving frames.
Uniform inverse estimates on a smaller chart extend the comparison
to pairs of distinct endpoints.
-/

@[expose] public section
open Filter Function Set Metric Topology
open scoped NNReal
namespace OneSided.BlockCharts

variable {M E V : Type} [MetricSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {f : M ≃ₜ M} {B : BlockCharts f E V}
  {J : M → M → E ≃ₗᵢ[ℝ] E}

/-- Along an exact step test the variation of the horizontal derivative.
Across nearby target labels test only the value at the origin. -/
structure JumpChords (B : BlockCharts f E V) (J : M → M → E ≃ₗᵢ[ℝ] E) where
  r : ℝ
  K : ℝ
  α : ℝ
  radius : 0 < r
  nonneg : 0 ≤ K
  positive : 0 < α
  derivative : ∀ x z, ‖z‖ ≤ r →
    ‖(ContinuousLinearMap.fst ℝ E V).comp (B.D x (f x) z) -
      (B.stable x).toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ E V)‖ ≤ K * ‖z‖ ^ α
  jump : ∀ a x y, dist (f a) x < r → dist (f a) y < r →
    dist (B.ψ a y 0).1 ((J x y).symm (J x x (B.ψ a x 0).1)) ≤ K * dist x y ^ α

namespace JumpChords

variable [CompactSpace M] (G : B.JumpChords J)

/-- Recover coordinates of the same point by applying the two
transitions to zero at its predecessor. -/
theorem common_point :
    ∃ r > (0 : ℝ), ∀ x y z w, ‖z‖ ≤ r → ‖w‖ ≤ r → B.φ x z = B.φ y w →
      dist w.1 ((J x y).symm (J x x z.1)) ≤ G.K * dist x y ^ G.α := by
  obtain ⟨R,h⟩ := B.transition_bounds zero_lt_one
  let r := min R (min G.r R / B.A / 2)
  have hr : 0 < r := lt_min h.pos (half_pos (div_pos (lt_min G.radius h.pos) B.posA))
  have he (p : M) (z) (hz : ‖z‖ ≤ r) (a : M) (ha : f a = B.φ p z) :
      dist (f a) p < G.r ∧ B.ψ a p 0 = z := by
    have hm := mem_closedBall.mpr ((dist_zero_right z).trans_le (hz.trans (min_le_left _ _)))
    have hh := h.chart p z hm 0 (mem_closedBall_self h.pos.le)
    rw [B.center,dist_zero_right,← ha] at hh
    have hs := hh.trans_lt ((mul_comm _ _).trans_lt ((lt_div_iff₀ B.posA).mp
      ((hz.trans (min_le_right _ _)).trans_lt
        (half_lt_self (div_pos (lt_min G.radius h.pos) B.posA)))))
    obtain ⟨hs₁,hs₂⟩ := lt_min_iff.mp hs
    exact ⟨hs₁,(h.step a p hs₂ _ (mem_closedBall_self h.pos.le) _ hm).mp
      (by rw [B.center,ha])⟩
  refine ⟨r,hr,fun x y z w hz hw heq => ?_⟩
  let a := f.symm (B.φ x z)
  have ha : f a = B.φ x z := f.apply_symm_apply _
  obtain ⟨hx,he₁⟩ := he x z hz a ha
  obtain ⟨hy,he₂⟩ := he y w hw a (ha.trans heq)
  rw [← he₁,← he₂]
  exact G.jump _ _ _ hx hy

omit [CompactSpace M] in
private theorem test {x y : M} {z w : E × V} {R : ℝ}
    (hin : dist w.1 ((J x y).symm (J x x z.1)) ≤ R)
    (hout : dist (B.ψ y (f y) w).1 ((J (f x) (f y)).symm
      (J (f x) (f x) (B.ψ x (f x) z).1)) ≤ R)
    (h₁ : dist (B.ψ x (f x) z).1 (B.stable x z.1) ≤ R)
    (h₂ : dist (B.ψ y (f y) w).1 (B.stable y w.1) ≤ R) :
    ‖HolderChords.difference B J x y (J x x z.1)‖ ≤ 4 * R := by
  let u := (J x y).symm (J x x z.1)
  have hl : dist (B.stable y u) (B.stable y w.1) ≤ R := by
    have h : ‖(B.stable y).toContinuousLinearMap‖ ≤ B.a := (B.germ y).self_of_nhds.1
    have ha : (B.a : ℝ) ≤ 1 :=
      NNReal.coe_le_one.mpr ((le_add_of_nonneg_right B.tolerance.le).trans B.lt.le)
    rw [dist_eq_norm,← map_sub]
    exact (((B.stable y).toContinuousLinearMap.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (h.trans ha))).trans
        (by rw [← dist_eq_norm,dist_comm]; exact hin)
  rw [← (J (f x) (f y)).isometry.dist_eq,LinearIsometryEquiv.apply_symm_apply] at hout
  change ‖J (f x) (f y) (B.stable y u) -
    J (f x) (f x) (B.stable x ((J x x).symm (J x x z.1)))‖ ≤ _
  rw [LinearIsometryEquiv.symm_apply_apply,← dist_eq_norm]
  apply (dist_triangle _ (J (f x) (f x) (B.ψ x (f x) z).1) _).trans
  rw [(J (f x) (f x)).isometry.dist_eq,show 4*R = ((R+R)+R)+R by ring]
  refine add_le_add ?_ h₁
  apply (dist_triangle _ (J (f x) (f y) (B.ψ y (f y) w).1) _).trans
  rw [(J (f x) (f y)).isometry.dist_eq]
  exact add_le_add ((dist_triangle _ (B.stable y w.1) _).trans
    (add_le_add hl ((dist_comm _ _).trans_le h₂))) hout

include G in
/-- Continuity at the diagonal is a consequence of the common-point
comparison and the original derivative error. -/
theorem regular :
    FiberCocycle.ContinuousInFrames (g := ⇑f) (V := fun _ => E) B.stable J := by
  intro x
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  let L := max 1 (B.B * (1+B.A))
  have hL : 1 ≤ L := le_max_left _ _
  have hL' := zero_lt_one.trans_le hL
  let e := ε / 8 / L
  have he : 0 < e := div_pos (by positivity) hL'
  obtain ⟨R,h⟩ := B.transition_bounds he
  obtain ⟨r,hr,hc⟩ := G.common_point
  obtain ⟨u,hu,hu',hs⟩ := h.outputs hr
  let t := min (min u r / L) (B.ρ / (1+B.A)) / 2
  have hA := B.posA
  have ht₁ := lt_min (div_pos (lt_min hu hr) hL') (div_pos B.pos (by positivity : 0 < 1+B.A))
  have ht : 0 < t := half_pos ht₁
  obtain ⟨ht₂,ht₃⟩ := lt_min_iff.mp (half_lt_self ht₁)
  have ht' : L*t ≤ min u r := (mul_comm _ _).trans_le ((lt_div_iff₀ hL').mp ht₂).le
  have ht'' : t ≤ L*t := le_mul_of_one_le_left ht.le hL
  have small (y : M) (v : E × V) (hv : ‖v‖ ≤ L*t) :
      dist (B.φ y v) y ≤ B.A * ‖v‖ ∧ ‖v‖ ≤ r ∧
      B.φ (f y) (B.ψ y (f y) v) = f (B.φ y v) ∧ ‖B.ψ y (f y) v‖ ≤ r ∧
      dist (B.ψ y (f y) v).1 (B.stable y v.1) ≤ ε/8 * t := by
    have hv' := (hv.trans ht').trans (min_le_left _ _)
    have hm := mem_closedBall.mpr ((dist_zero_right v).trans_le (hv'.trans hu'))
    obtain ⟨hs₁,hs₂⟩ := hs y _ ((dist_self _).trans_le hu.le) v hv'
    have hh := h.chart y _ hm _ (mem_closedBall_self h.pos.le)
    rw [B.center,dist_zero_right] at hh
    have he' := h.horizontal y _ ((dist_self _).trans_lt h.pos) v hm
    have h₀ : B.ψ y (f y) 0 = 0 := B.travel_zero y 1
    rw [h₀,Prod.fst_zero,sub_zero] at he'
    refine ⟨hh,(hv.trans ht').trans (min_le_right _ _),hs₁,hs₂,?_⟩
    exact he'.trans ((mul_le_mul_of_nonneg_left hv he.le).trans_eq
      (by rw [← mul_assoc,div_mul_cancel₀ _ hL'.ne']))
  have hlim : Tendsto (fun s : ℝ => G.K * s ^ G.α) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using
      ((show Tendsto (fun s : ℝ => s) (𝓝 0) (𝓝 0) from tendsto_id).rpow_const_nhds_zero
        G.positive).const_mul G.K
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp (hlim.eventually_lt_const
    (show 0 < ε/8 * t by positivity))
  have hcomp {p q : M} (hp : dist p q < δ) : G.K * dist p q ^ G.α ≤ ε/8*t :=
    (hb (y := dist p q) (by rwa [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg])).le
  obtain ⟨d,hd,hd'⟩ := Metric.continuousAt_iff.mp (f.continuous.continuousAt (x := x)) δ hδ
  refine ⟨min t (min d δ),lt_min ht (lt_min hd hδ),fun y hy => ?_⟩
  obtain ⟨hy₁,hy₂⟩ := lt_min_iff.mp hy
  obtain ⟨hy₃,hy₄⟩ := lt_min_iff.mp hy₂
  rw [dist_eq_norm]
  change ‖HolderChords.difference B J x y‖ < ε
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (half_pos hε).le
  intro v hv
  let z : E × V := ((J x x).symm (t • v),0)
  have hz : ‖z‖ = t := by
    simp only [z,Prod.norm_def,norm_zero,max_eq_left ht.le,
      LinearIsometryEquiv.norm_map,norm_smul_of_nonneg ht.le,hv,mul_one]
  obtain ⟨hx,hz₁,hz₂,hz₃,hz₄⟩ := small x z (hz.trans_le ht'')
  have hdist : dist y (B.φ x z) ≤ (1+B.A)*t := by
    rw [hz] at hx
    linarith only [dist_triangle_right y (B.φ x z) x,hx,hy₁]
  obtain ⟨w,hw,hw'⟩ := B.lift _ _ (hdist.trans_lt
    ((mul_comm _ _).trans_lt ((lt_div_iff₀ (by positivity : 0 < 1+B.A)).mp ht₃)))
  have hm : ‖w‖ ≤ L*t := by
    apply (hw'.trans (mul_le_mul_of_nonneg_left hdist B.posB.le)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) ht.le
  obtain ⟨_,hw₁,hw₂,hw₃,hw₄⟩ := small y w hm
  have h₁ := (hc _ _ _ _ hz₁ hw₁ hw.symm).trans (hcomp ((dist_comm _ _).trans_lt hy₄))
  have h₂ := (hc _ _ _ _ hz₃ hw₃ (by rw [hz₂,hw₂,hw])).trans
    (hcomp ((dist_comm _ _).trans_lt (hd' hy₃)))
  have h₃ := test h₁ h₂ hz₄ hw₄
  rw [show J x x z.1 = t • v from (J x x).apply_symm_apply _,map_smul,
    norm_smul_of_nonneg ht.le] at h₃
  exact le_of_mul_le_mul_left (h₃.trans_eq (by ring)) ht

variable [FiniteDimensional ℝ E]

include G in
/-- A common inverse Lipschitz bound follows from the regularity of
the stable block, the vertical expansion and the common target estimate. -/
theorem chart_lower :
    ∃ r > (0 : ℝ), ∃ L > (0 : ℝ), ∀ x z w, ‖z‖ ≤ r → ‖w‖ ≤ r →
      dist z w ≤ L * dist (B.φ x z) (B.φ x w) := by
  obtain ⟨L,hL,hl⟩ := B.linear_lower J G.regular
  let e := 1/(2*L)
  have he : 0 < e := by unfold e; positivity
  obtain ⟨R,h⟩ := B.transition_bounds he
  obtain ⟨r,hr,hr',K,hK,hb⟩ := h.common_target he
  refine ⟨r,hr,2*L*K,by positivity,fun x z w hz hw => ?_⟩
  have hm {v : E × V} (hv : ‖v‖ ≤ r) : v ∈ closedBall 0 R :=
    mem_closedBall.mpr ((dist_zero_right _).trans_le (hv.trans hr'))
  let u := B.ψ x (f x) z - B.ψ x (f x) w
  have hu : ‖u‖ ≤ K * dist (B.φ x z) (B.φ x w) := by
    unfold u
    rw [← dist_eq_norm]
    exact hb x z w hz hw
  have hd : ‖u - B.linearStep x (z-w)‖ ≤ e * dist z w :=
    h.error x _ ((dist_self _).trans_lt h.pos) _ (hm hz) _ (hm hw)
  have hh := (hl x (z-w)).trans (mul_le_mul_of_nonneg_left
    ((norm_le_insert _ _).trans (add_le_add hu hd)) hL.le)
  rw [← dist_eq_norm,mul_add,← mul_assoc L e,show L * e = 1/2 by unfold e; field_simp] at hh
  linarith only [hh]

include G in
/-- Separate the two operations of moving the chart center and
moving the endpoint. Only the latter costs the inverse chart bound. -/
theorem holder : Nonempty (B.HolderChords J) := by
  obtain ⟨R,h⟩ := B.transition_bounds zero_lt_one
  obtain ⟨d,hd,L,hL,hl⟩ := G.chart_lower
  obtain ⟨u,hu,hu'⟩ := G.common_point
  obtain ⟨δ,hδ,hw⟩ := B.small_lifts (lt_min hd hu)
  let b := min δ (1/2)
  have hb : 0 < b := lt_min hδ (by norm_num)
  let r := min (min G.r R) (min (min d u) (min (b/2) (b/2/B.A)))
  have hr : 0 < r := lt_min (lt_min G.radius h.pos)
    (lt_min (lt_min hd hu) (lt_min (half_pos hb) (div_pos (half_pos hb) B.posA)))
  have hr₁ : r ≤ min d u := (min_le_right _ _).trans (min_le_left _ _)
  have hr₂ : r ≤ min (b/2) (b/2/B.A) := (min_le_right _ _).trans (min_le_right _ _)
  have small (x : M) (z : E × V) (hz : ‖z‖ ≤ r) : dist (B.φ x z) x ≤ b/2 := by
    have hh := h.chart x z
      (mem_closedBall.mpr ((dist_zero_right _).trans_le
        (hz.trans ((min_le_left _ _).trans (min_le_right _ _))))) _
      (mem_closedBall_self h.pos.le)
    rw [B.center,dist_zero_right] at hh
    exact hh.trans ((mul_comm _ _).trans_le ((le_div_iff₀ B.posA).mp
      ((hz.trans hr₂).trans (min_le_right _ _))))
  let β := min G.α 1
  have hβ : 0 < β := lt_min G.positive zero_lt_one
  have hr' : r ≤ 1 := (hr₂.trans (min_le_left _ _)).trans
    ((half_lt_self hb).le.trans ((min_le_right _ _).trans (by norm_num)))
  have lower {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ r) : t ^ G.α ≤ t ^ β :=
    Real.rpow_le_rpow_of_exponent_ge' ht (ht'.trans hr') hβ.le (min_le_left _ _)
  refine ⟨r,G.K+L,β,hr,add_nonneg G.nonneg hL.le,hβ,?_,?_⟩
  · intro x z hz
    apply (G.derivative _ _ (hz.trans ((min_le_left _ _).trans (min_le_left _ _)))).trans
    exact mul_le_mul (le_add_of_nonneg_right hL.le) (lower (norm_nonneg _) hz)
      (Real.rpow_nonneg (norm_nonneg _) _) (add_nonneg G.nonneg hL.le)
  intro x y z w hz hw' hxy
  have hx := hxy.trans_le (hr₂.trans (min_le_left _ _))
  have hy : dist y (B.φ x z) < b := by
    rw [dist_comm] at hx
    exact (dist_triangle_right _ _ _).trans_lt
      ((add_lt_add_of_lt_of_le hx (small x z hz)).trans_eq (add_halves b))
  obtain ⟨v,hv,_,hv'⟩ := hw y (B.φ x z) (hy.trans_le (min_le_left _ _))
  have h₁ := hu' x y z v ((hz.trans hr₁).trans (min_le_right _ _))
    (hv'.trans (min_le_right _ _)) hv.symm
  have h₂ := hl y w v ((hw'.trans hr₁).trans (min_le_left _ _))
    (hv'.trans (min_le_left _ _))
  rw [hv,dist_comm (B.φ y w)] at h₂
  have h₃ : dist (B.φ x z) (B.φ y w) ≤ 1 := by
    have hb' : b ≤ 1/2 := min_le_right _ _
    rw [dist_comm] at hy
    linarith only [hy,hb',small y w hw',dist_triangle_right (B.φ x z) (B.φ y w) y]
  rw [add_mul,add_comm (G.K * _)]
  apply (dist_triangle _ v.1 _).trans
  apply add_le_add
  · apply ((show dist w.1 v.1 ≤ dist w v from le_max_left _ _).trans h₂).trans
    apply mul_le_mul_of_nonneg_left _ hL.le
    apply le_trans _ (Real.rpow_le_rpow dist_nonneg
      (le_add_of_nonneg_left dist_nonneg) hβ.le)
    exact (Real.rpow_one _).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_ge' dist_nonneg h₃ hβ.le (min_le_right _ _))
  · exact h₁.trans (mul_le_mul_of_nonneg_left
      ((lower dist_nonneg hxy.le).trans (Real.rpow_le_rpow dist_nonneg
        (le_add_of_nonneg_right dist_nonneg) hβ.le)) G.nonneg)

noncomputable def toHolderChords (G : B.JumpChords J) : B.HolderChords J := G.holder.some

end JumpChords

/-- In the other direction the zero-input comparison is obtained by
taking the two representatives of the image of the same center. -/
theorem HolderChords.jump_chords [CompactSpace M] (G : B.HolderChords J) :
    Nonempty (B.JumpChords J) := by
  obtain ⟨R,h⟩ := B.transition_bounds zero_lt_one
  obtain ⟨t,ht,_,hs⟩ := h.outputs G.radius
  refine ⟨min t (G.r/2),G.K,G.α,lt_min ht (half_pos G.radius),G.nonneg,G.positive,?_,?_⟩
  · exact fun x z hz => G.derivative _ _ ((hz.trans (min_le_right _ _)).trans
      (half_lt_self G.radius).le)
  intro a x y hx hy
  obtain ⟨hx₁,hx₂⟩ := lt_min_iff.mp hx
  obtain ⟨hy₁,hy₂⟩ := lt_min_iff.mp hy
  obtain ⟨hex,hbx⟩ := hs a x hx₁.le _ (norm_zero.trans_le ht.le)
  obtain ⟨hey,hby⟩ := hs a y hy₁.le _ (norm_zero.trans_le ht.le)
  have hxy := (dist_triangle_left _ _ _).trans_lt ((add_lt_add hx₂ hy₂).trans_eq (add_halves _))
  have hc := G.compare x y _ _ hbx hby hxy
  rwa [hex,hey,dist_self,add_zero] at hc

theorem jumpChords_iff [CompactSpace M] [FiniteDimensional ℝ E] :
    Nonempty (B.JumpChords J) ↔ Nonempty (B.HolderChords J) :=
  ⟨fun ⟨G⟩ => G.holder,fun ⟨G⟩ => G.jump_chords⟩

end OneSided.BlockCharts
