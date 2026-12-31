module

public import OneSided.BlockRemainder
public import OneSided.TransportVariation

/-!
# Approximate consistency of isometric identifications

Start with a test vector at one corner, represented by one small
horizontal displacement in the ambient chart. Lift its image into each
of the three other charts. The four comparisons now use exactly the
same ambient point. Their sum controls the operator norm of the defect.
-/

@[expose] public section
open Filter Metric Set Topology

namespace OneSided.BlockCharts.HolderChords

variable {M E V : Type} [MetricSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {f : M ≃ₜ M} {B : BlockCharts f E V}
  {C : Cocycle (⇑f) E} {H : C.StepCharts} (G : B.HolderChords H.J)

private theorem quadrilateral (I J K L : E ≃ₗᵢ[ℝ] E)
    {a b c d : E} {r : ℝ}
    (h₁ : dist b (I a) ≤ r) (h₂ : dist c (J b) ≤ r)
    (h₃ : dist d (K a) ≤ r) (h₄ : dist c (L d) ≤ r) :
    dist (L.symm (J (I a))) (K a) ≤ 4 * r := by
  rw [← L.isometry.dist_eq,L.apply_symm_apply]
  have h₅ : dist (J (I a)) (J b) ≤ r := by rw [J.isometry.dist_eq,dist_comm]; exact h₁
  have h₆ : dist (L d) (L (K a)) ≤ r := by rw [L.isometry.dist_eq]; exact h₃
  rw [dist_comm] at h₂
  linarith only [h₂,h₄,h₅,h₆,dist_triangle (J (I a)) (J b) c,
    dist_triangle (J (I a)) c (L d),dist_triangle (J (I a)) (L d) (L (K a))]

variable [CompactSpace M]

private theorem uniform_tests :
    ∃ ρ t : ℝ, 0 < ρ ∧ ρ ≤ G.r ∧ 0 < t ∧ t ≤ G.r ∧ ∀ x : M, ∀ v : E, ‖v‖ = 1 →
      ∀ y : M, dist x y < ρ → ∃ w, ‖w‖ ≤ G.r ∧ B.φ y w = B.φ x (t • v,0) := by
  obtain ⟨d,hd,h⟩ := uniform_blocks (g := f)
    (P := fun x _ z w => dist (B.φ x z) (B.φ x w) ≤ B.A * dist z w)
    (fun x => (B.germ x).mono fun _ ht => ht.2.2.1)
  let s := min B.ρ (G.r/B.B)
  have hs : 0 < s := lt_min B.pos (div_pos G.radius B.posB)
  let t := min G.r (min d (s/2/B.A))
  have ht : 0 < t := lt_min G.radius (lt_min hd (div_pos (half_pos hs) B.posA))
  refine ⟨min G.r (s/2),t,lt_min G.radius (half_pos hs),min_le_left _ _,ht,min_le_left _ _,
    fun x v hv y hy => ?_⟩
  have he : dist (t • v,(0 : V)) (0 : E × V) = t := by
    rw [dist_zero_right,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),
      norm_smul,hv,mul_one,Real.norm_of_nonneg ht.le]
  have hu := h x (f x) ((dist_self _).trans_lt hd) (t • v,(0 : V))
    (mem_closedBall.mpr (he.trans_le ((min_le_right _ _).trans (min_le_left _ _)))) 0
    (mem_closedBall_self hd.le)
  rw [B.center,he,dist_comm] at hu
  have ha := hu.trans ((mul_comm _ _).trans_le ((le_div_iff₀ B.posA).mp
    ((min_le_right _ _).trans (min_le_right _ _))))
  have hb : dist y (B.φ x (t • v,0)) < s := by
    rw [dist_comm x y] at hy
    exact (dist_triangle _ x _).trans_lt
      ((add_lt_add_of_lt_of_le (hy.trans_le (min_le_right _ _)) ha).trans_eq (add_halves s))
  obtain ⟨w,hw,hb'⟩ := B.lift _ _ (hb.trans_le (min_le_left _ _))
  exact ⟨w,hb'.trans ((mul_comm _ _).trans_le
    ((le_div_iff₀ B.posB).mp (hb.le.trans (min_le_right _ _)))),hw⟩

omit [CompactSpace M] in
private theorem common_point {x y : M} {z w : E × V} {r : ℝ}
    (hr : r ≤ G.r) (hz : ‖z‖ ≤ G.r) (hw : ‖w‖ ≤ G.r)
    (hxy : dist x y < r) (he : B.φ x z = B.φ y w) :
    dist w.1 (H.identify x y z.1) ≤ G.K * r ^ G.α := by
  have h := G.compare x y z w hz hw (hxy.trans_le hr)
  rw [he,dist_self,add_zero] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow dist_nonneg hxy.le G.positive.le) G.nonneg)

include G in
/-- The same Hölder exponent controls transport around a small
quadrilateral. No continuity away from the diagonal is needed. -/
theorem diagonalControl : H.DiagonalControl := by
  obtain ⟨ρ,t,hρ,hρ',ht,ht',hu⟩ := G.uniform_tests
  have hK := G.nonneg
  refine ⟨ρ,4*G.K/t,G.α,hρ,by positivity,G.positive,fun x y r hxy hr => ?_⟩
  have hp := dist_nonneg.trans_lt hxy
  have h₁ : ∀ᶠ p : M × M in 𝓝 (x,y), dist x p.1 < r ∧ dist y p.2 < r ∧
      dist p.1 p.2 < r ∧ dist x p.2 < r := by
    have h₁ := ((continuous_const (y := x)).dist continuous_fst).tendsto (x,y)
    have h₂ := ((continuous_const (y := y)).dist continuous_snd).tendsto (x,y)
    have h₃ := (continuous_fst.dist continuous_snd).tendsto (x,y)
    have h₄ := ((continuous_const (y := x)).dist continuous_snd).tendsto (x,y)
    exact (h₁.eventually_lt_const ((dist_self _).trans_lt hp)).and
      ((h₂.eventually_lt_const ((dist_self _).trans_lt hp)).and
        ((h₃.eventually_lt_const hxy).and (h₄.eventually_lt_const hxy)))
  filter_upwards [h₁] with p hp'
  obtain ⟨hxp,hyq,hpq,hxq⟩ := hp'
  let T := (H.fixed x y p.1 p.2 (H.identify p.1 p.2).toContinuousLinearEquiv
    ).toContinuousLinearMap - (H.identify x y : E →L[ℝ] E)
  rw [dist_eq_norm]
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun v hv => ?_
  have hz : ‖(t • v,(0 : V))‖ ≤ G.r := by
    rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),
      norm_smul,hv,mul_one,Real.norm_of_nonneg ht.le]
    exact ht'
  obtain ⟨b,hb,eb⟩ := hu x v hv p.1 (hxp.trans hr)
  obtain ⟨c,hc,ec⟩ := hu x v hv p.2 (hxq.trans hr)
  obtain ⟨d,hd,ed⟩ := hu x v hv y (hxy.trans hr)
  have hr' := hr.le.trans hρ'
  have he := quadrilateral (H.identify x p.1) (H.identify p.1 p.2)
    (H.identify x y) (H.identify y p.2)
    (G.common_point hr' hz hb hxp eb.symm)
    (G.common_point hr' hb hc hpq (eb.trans ec.symm))
    (G.common_point hr' hz hd hxy ed.symm)
    (G.common_point hr' hd hc hyq (ed.trans ec.symm))
  change ‖T v‖ ≤ _
  apply le_of_mul_le_mul_left _ ht
  calc
    _ = ‖T (t • v)‖ := by rw [map_smul,norm_smul,Real.norm_of_nonneg ht.le]
    _ ≤ 4 * (G.K * r ^ G.α) := by rw [dist_eq_norm] at he; exact he
    _ = t * (4 * G.K / t * r ^ G.α) := by rw [← mul_assoc t,mul_div_cancel₀ _ ht.ne',mul_assoc]

end OneSided.BlockCharts.HolderChords
