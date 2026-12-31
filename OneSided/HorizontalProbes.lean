module

public import OneSided.BlockRemainder
public import OneSided.AmbientLipschitz

/-!
# Testing two stable matrices on the same ambient displacement

Take a horizontal vector in the first chart and lift its endpoint into
the second chart. Compare both the original point and its image, using
the same ambient point in each comparison. The error is the sum of two
Taylor remainders and two errors of the moving frames.
-/

@[expose] public section
open Filter Function Metric Set Topology
open scoped NNReal
namespace OneSided.BlockCharts.HolderChords

variable {M E V : Type} [MetricSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {f : M ≃ₜ M} {B : BlockCharts f E V}
  {J : M → M → E ≃ₗᵢ[ℝ] E} (G : B.HolderChords J)

noncomputable def difference (B : BlockCharts f E V) (J : M → M → E ≃ₗᵢ[ℝ] E) (x y : M) :=
  (FiberCocycle.inFrames (J x y) (J (f x) (f y)) (B.stable y)).toContinuousLinearMap -
  (FiberCocycle.inFrames (J x x) (J (f x) (f x)) (B.stable x)).toContinuousLinearMap

private theorem compare_same {x y : M} {z w : E × V}
    (hx : ‖z‖ ≤ G.r) (hy : ‖w‖ ≤ G.r) (h : dist x y < G.r)
    (he : B.φ x z = B.φ y w) :
    dist (J x y w.1) (J x x z.1) ≤ G.K * dist x y ^ G.α := by
  have hd := G.compare x y z w hx hy h
  rwa [he,dist_self,add_zero,← (J x y).isometry.dist_eq,
    LinearIsometryEquiv.apply_symm_apply] at hd

theorem test {x y : M} {z w : E × V} {R : ℝ}
    (hx : ‖z‖ ≤ G.r) (hy : ‖w‖ ≤ G.r) (h : dist x y < G.r)
    (he : B.φ x z = B.φ y w)
    (hx' : ‖B.ψ x (f x) z‖ ≤ G.r) (hy' : ‖B.ψ y (f y) w‖ ≤ G.r)
    (h' : dist (f x) (f y) < G.r)
    (he' : B.φ (f x) (B.ψ x (f x) z) = B.φ (f y) (B.ψ y (f y) w))
    (h₁ : dist (B.ψ x (f x) z).1 (B.stable x z.1) ≤ R)
    (h₂ : dist (B.ψ y (f y) w).1 (B.stable y w.1) ≤ R) :
    ‖difference B J x y (J x x z.1)‖ ≤
      G.K * dist x y ^ G.α + R + G.K * dist (f x) (f y) ^ G.α + R := by
  have hi := G.compare_same hx hy h he
  have ho := G.compare_same hx' hy' h' he'
  let u := (J x y).symm (J x x z.1)
  have hu : dist u w.1 ≤ G.K * dist x y ^ G.α := by
    rw [← (J x y).isometry.dist_eq,dist_comm]
    simp only [u,LinearIsometryEquiv.apply_symm_apply,hi]
  change ‖J (f x) (f y) (B.stable y u) -
    J (f x) (f x) (B.stable x ((J x x).symm (J x x z.1)))‖ ≤ _
  rw [LinearIsometryEquiv.symm_apply_apply,← dist_eq_norm]
  apply (dist_triangle _ (J (f x) (f x) (B.ψ x (f x) z).1) _).trans
  rw [(J (f x) (f x)).isometry.dist_eq]
  refine add_le_add ?_ h₁
  apply (dist_triangle _ (J (f x) (f y) (B.ψ y (f y) w).1) _).trans
  rw [(J (f x) (f y)).isometry.dist_eq]
  exact add_le_add ((dist_triangle _ (B.stable y w.1) _).trans
    (add_le_add ((stable_le B y _ _).trans hu) (dist_comm _ _ |>.trans_le h₂))) ho


variable [CompactSpace M]

/-- Simultaneous radius for Taylor comparison and the true image. -/
theorem domain :
    ∃ r : ℝ, 0 < r ∧ r ≤ G.r ∧ ∀ x z, ‖z‖ ≤ r →
      dist x (B.φ x z) ≤ B.A * ‖z‖ ∧ ‖B.ψ x (f x) z‖ ≤ G.r ∧
      f (B.φ x z) = B.φ (f x) (B.ψ x (f x) z) ∧
      dist (B.ψ x (f x) z).1 (B.stable x z.1) ≤ G.K * ‖z‖ ^ G.α * ‖z‖ := by
  obtain ⟨d,hd,hd',ht⟩ := G.taylor
  obtain ⟨R,hR,hφ,hψ,_⟩ := B.ambient_control (ε := 1) zero_lt_one
  obtain ⟨δ,hδ,hδ'⟩ := B.small_lifts (lt_min hR G.radius)
  obtain ⟨u,hu,h⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) δ hδ
  refine ⟨min d (min R (u/2/B.A)),lt_min hd (lt_min hR (div_pos (half_pos hu) B.posA)),
    (min_le_left _ _).trans hd',fun x z hz => ?_⟩
  obtain ⟨hz₁,hz₂⟩ := le_min_iff.mp hz
  obtain ⟨hz₃,hz₄⟩ := le_min_iff.mp hz₂
  have hx := hφ x z hz₃
  obtain ⟨w,hw,_,hw'⟩ := hδ' _ _ (h (hx.trans_lt
    ((mul_comm _ _).trans_le ((le_div_iff₀ B.posA).mp hz₄) |>.trans_lt (half_lt_self hu))))
  have he := (hψ x z hz₃ w (hw'.trans (min_le_left _ _))).mp hw.symm
  exact ⟨hx,by rw [he]; exact hw'.trans (min_le_right _ _),
    by rw [he,hw],ht _ _ hz₁⟩

omit [CompactSpace M] in
private theorem taylor_mono {z : E × V} {x : M} {t : ℝ} (hz : ‖z‖ ≤ t)
    (h : dist (B.ψ x (f x) z).1 (B.stable x z.1) ≤ G.K * ‖z‖ ^ G.α * ‖z‖) :
    dist (B.ψ x (f x) z).1 (B.stable x z.1) ≤ G.K * t ^ G.α * t :=
  h.trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) hz G.positive.le) G.nonneg) hz (norm_nonneg _)
    (mul_nonneg G.nonneg (Real.rpow_nonneg ((norm_nonneg _).trans hz) _)))

theorem probes :
    ∃ d L R : ℝ, 0 < d ∧ 0 < L ∧ 1 ≤ R ∧
    ∀ x y t, 0 < t → t < d → dist x y ≤ t → ∀ u, ‖u‖ = t →
      ‖difference B J x y u‖ ≤
        G.K * dist x y ^ G.α + G.K * (R*t) ^ G.α * (R*t) +
        G.K * (L*dist x y) ^ G.α + G.K * (R*t) ^ G.α * (R*t) := by
  obtain ⟨r,hr,hr',hb⟩ := G.domain
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    isCompact_univ B.ambient_forward.locallyLipschitzOn
  let L := max (1:ℝ) K
  let R := max 1 (B.B * (1+B.A))
  have hL : (0:ℝ) < L := zero_lt_one.trans_le (le_max_left _ _)
  have hR : 1 ≤ R := le_max_left _ _
  have h₀ := zero_lt_one.trans_le hR
  have hA := B.posA
  refine ⟨min (min (r/R) (B.ρ/(1+B.A))) (G.r/L),L,R,
    lt_min (lt_min (div_pos hr h₀) (div_pos B.pos (by positivity))) (div_pos G.radius hL),
    hL,hR,fun x y t ht hsmall hxy u hu => ?_⟩
  obtain ⟨hs₁,hs₂⟩ := lt_min_iff.mp hsmall
  obtain ⟨hs₃,hs₄⟩ := lt_min_iff.mp hs₁
  have ht₁ : R*t < r := (mul_comm _ _).trans_lt ((lt_div_iff₀ h₀).mp hs₃)
  have ht₂ : t ≤ R*t := le_mul_of_one_le_left ht.le hR
  let z : E × V := ((J x x).symm u,0)
  have hz : ‖z‖ = t := by
    simp only [z,Prod.norm_def,LinearIsometryEquiv.norm_map,norm_zero,hu,max_eq_left ht.le]
  have hl := hz.trans_le ht₂
  obtain ⟨hx,hx',hex,h₁⟩ := hb x z (hl.trans ht₁.le)
  have hu' : dist y (B.φ x z) ≤ (1+B.A)*t := by
    rw [hz] at hx
    linarith [dist_triangle y x (B.φ x z),dist_comm x y]
  obtain ⟨w,hw,hw'⟩ := B.lift _ _ (hu'.trans_lt
    ((mul_comm _ _).trans_lt ((lt_div_iff₀ (by positivity : 0 < 1+B.A)).mp hs₄)))
  have hm : ‖w‖ ≤ R*t := by
    apply (hw'.trans (mul_le_mul_of_nonneg_left hu' B.posB.le)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) ht.le
  obtain ⟨_,hy',hey,h₂⟩ := hb y w (hm.trans ht₁.le)
  have hdist := ((lipschitzOnWith_univ.mp hK).dist_le_mul x y).trans
    (mul_le_mul_of_nonneg_right (show (K:ℝ) ≤ L from le_max_right _ _) dist_nonneg)
  have hf := hdist.trans_lt (((mul_le_mul_of_nonneg_left hxy hL.le).trans_eq
    (mul_comm _ _)).trans_lt ((lt_div_iff₀ hL).mp hs₂))
  have h := G.test (hl.trans (ht₁.le.trans hr')) (hm.trans (ht₁.le.trans hr'))
    ((hxy.trans ht₂).trans_lt (ht₁.trans_le hr')) hw.symm hx' hy' hf
    (by rw [← hex,← hey,hw]) (G.taylor_mono hl h₁) (G.taylor_mono hm h₂)
  rw [show J x x z.1 = u from (J x x).apply_symm_apply u] at h
  exact h.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow dist_nonneg hdist G.positive.le) G.nonneg)) le_rfl)

end OneSided.BlockCharts.HolderChords
