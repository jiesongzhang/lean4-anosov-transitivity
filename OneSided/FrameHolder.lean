module

public import OneSided.FrameCriterion
public import OneSided.FrameJoint

/-!
# Hölder estimates for finite iterates in moving frames

The neighborhood, norm bound and coordinate growth bound are uniform over
all exact pairs of frames. Intermediate frames may be chosen separately for
each orbit segment, without selecting a continuous section.
-/

@[expose] public section
open Manifold Function Filter Topology Metric Set

namespace OneSided.FrameAtlas

variable {M T E V : Type} [MetricSpace M] [MetricSpace T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g : M ≃ₜ M} {F : FrameAtlas M T E V}

/-- A single Hölder exponent for the full derivative on exact steps
and for comparing the horizontal coordinates of a common point. -/
structure RegularDerivative (F : FrameAtlas M T E V) (f : M ≃ₜ M) where
  r : ℝ
  K : ℝ
  α : ℝ
  pos : 0 < r
  nonneg : 0 ≤ K
  positive : 0 < α
  derivative : ∀ p q, f (F.π p) = F.π q → ∀ z, ‖z‖ ≤ r →
    ‖F.D f p q z - F.D f p q 0‖ ≤ K * ‖z‖ ^ α
  compare : ∀ p q, ∃ O : E ≃ₗᵢ[ℝ] E, ∀ x, dist x (F.π p) < r → dist x (F.π q) < r →
    dist (F.χ q x).1 (O (F.χ p x).1) ≤ K * dist (F.π p) (F.π q) ^ α

def RegularDerivative.horizontal (G : F.RegularDerivative f) : F.Horizontal f where
  r := G.r
  K := G.K
  α := G.α
  pos := G.pos
  nonneg := G.nonneg
  positive := G.positive
  compare := G.compare
  derivative := by
    intro p q he z hz
    rw [← ContinuousLinearMap.comp_sub]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le _ _ _)).trans
        (G.derivative p q he z hz))

variable [CompactSpace T]

private theorem compact_exact (F : FrameAtlas M T E V) (f : M ≃ₜ M) :
    IsCompact (F.exactPairs f) :=
  (isClosed_eq (f.continuous.comp (F.proj.comp continuous_fst))
    (F.proj.comp continuous_snd)).isCompact

set_option backward.isDefEq.respectTransparency false in
/-- Joint continuity is used only at exact pairs and the center.
The mean value theorem converts the derivative bound to a step estimate. -/
theorem Joint.uniform_step (hj : F.Joint f) (hd : F.NearDifferentiable f) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ z : E × V in 𝓝 0, ∀ p q, f (F.π p) = F.π q →
      ‖F.D f p q z‖ ≤ K ∧ ‖F.step f p q z‖ ≤ K * ‖z‖ := by
  let s := F.exactPairs f
  have hc := compact_exact F f
  have hcont : ContinuousOn (fun u : T × T => F.D f u.1 u.2 0) s := by
    intro u hu
    have ht : Tendsto (fun v : T × T => (v,(0 : E × V))) (𝓝 u) (𝓝 (u,0)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    exact ContinuousAt.continuousWithinAt ((hj u.1 u.2 hu).tendsto.comp ht)
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn
    (f := fun u : T × T => F.D f u.1 u.2 0) hcont
  let K := max 0 C + 1
  have hK : 0 < K := by unfold K; positivity
  have he : ∀ᶠ z : E × V in 𝓝 0, ∀ u ∈ s,
      DifferentiableAt ℝ (F.step f u.1 u.2) z ∧ ‖F.D f u.1 u.2 z‖ ≤ K := by
    apply hc.eventually_forall_of_forall_eventually
    intro u hu
    have ht : Tendsto (fun w : (E × V) × T × T => (w.2,w.1))
        (𝓝 (0,u)) (𝓝 (u,0)) := (continuous_snd.prodMk continuous_fst).tendsto _
    have hlt : ‖F.D f u.1 u.2 0‖ < K :=
      ((hC u hu).trans (le_max_right _ _)).trans_lt (lt_add_one _)
    have htn : Tendsto (fun v : (T × T) × E × V => ‖F.D f v.1.1 v.1.2 v.2‖)
        (𝓝 (u,0)) (𝓝 ‖F.D f u.1 u.2 0‖) := by
      have hl : Continuous (fun L : E × V →L[ℝ] E × V => ‖L‖) :=
        @continuous_norm (E × V →L[ℝ] E × V) _
      exact (hl.tendsto _).comp (hj u.1 u.2 hu).tendsto
    filter_upwards [ht.eventually (hd u hu),
      ht.eventually (htn.eventually_lt_const hlt)] with w hw hw'
    exact ⟨hw,le_of_lt hw'⟩
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp he
  refine ⟨K,hK,?_⟩
  filter_upwards [ball_mem_nhds (0 : E × V) hr] with z hz p q hpq
  refine ⟨(hsub hz (p,q) hpq).2,?_⟩
  have h := (convex_ball (0 : E × V) r).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := F.step f p q) (C := K)
    (fun _ hw => (hsub hw (p,q) hpq).1) (fun _ hw => (hsub hw (p,q) hpq).2)
    (mem_ball_self hr) hz
  rwa [F.zero hpq,sub_zero,sub_zero] at h

variable {W H : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H} [ChartedSpace H M]

/-- All decompositions through an intermediate frame admit the same
neighborhood for the chain rule. -/
theorem Smooth.uniform_chain (h : F.Smooth I) (hg : ContMDiff I I 1 g)
    (hf : ContMDiff I I 1 f) :
    ∀ᶠ z : E × V in 𝓝 0, ∀ p q r, g (F.π p) = F.π r → f (F.π r) = F.π q →
      F.D (g.trans f) p q z = (F.D f r q (F.step g p r z)).comp (F.D g p r z) := by
  let s := {u : (T × T) × T | g (F.π u.1.1) = F.π u.2 ∧ f (F.π u.2) = F.π u.1.2}
  have hs : IsCompact s := ((isClosed_eq
    (g.continuous.comp (F.proj.comp continuous_fst.fst)) (F.proj.comp continuous_snd)).inter
    (isClosed_eq (f.continuous.comp (F.proj.comp continuous_snd))
      (F.proj.comp continuous_fst.snd))).isCompact
  have hu : ∀ᶠ z : E × V in 𝓝 0, ∀ u ∈ s,
      F.D (g.trans f) u.1.1 u.1.2 z =
        (F.D f u.2 u.1.2 (F.step g u.1.1 u.2 z)).comp (F.D g u.1.1 u.2 z) := by
    apply hs.eventually_forall_of_forall_eventually
    rintro ⟨⟨p,q⟩,r⟩ ⟨he₁,he₂⟩
    have ht : Tendsto (fun w : (E × V) × (T × T) × T => ((w.2.1,w.1),w.2.2))
        (𝓝 (0,(p,q),r)) (𝓝 (((p,q),0),r)) :=
      ((continuous_snd.fst.prodMk continuous_fst).prodMk continuous_snd.snd).tendsto _
    exact ht.eventually (h.D_trans hg hf he₁ he₂)
  exact hu.mono fun _ hz p q r hp hq => hz ((p,q),r) ⟨hp,hq⟩

/-- When the observed row annihilates an invariant kernel, the Hölder
estimate only needs to be known in that row. The identity observation
gives the corresponding statement for the whole derivative. -/
private theorem projected_power {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (P : E × V →L[ℝ] Y) (h : F.Smooth I) (hf : ContMDiff I I 1 f) (hj : F.Joint f)
    {α K r : ℝ} (hα : 0 < α) (hK : 0 ≤ K) (hr : 0 < r)
    (hd : ∀ p q, f (F.π p) = F.π q → ∀ z, ‖z‖ ≤ r →
      ‖P.comp (F.D f p q z) - P.comp (F.D f p q 0)‖ ≤ K * ‖z‖ ^ α)
    (hP : ∀ p q, f (F.π p) = F.π q → ∀ L : E × V →L[ℝ] E × V,
      ‖(P.comp (F.D f p q 0)).comp L‖ ≤ ‖F.D f p q 0‖ * ‖P.comp L‖)
    {N : ℕ} (hN : 0 < N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z : E × V in 𝓝 0, ∀ p q, power f N (F.π p) = F.π q →
      ‖P.comp (F.D (power f N) p q z) - P.comp (F.D (power f N) p q 0)‖ ≤ C * ‖z‖ ^ α := by
  induction N with
  | zero => exact (Nat.lt_irrefl _ hN).elim
  | succ n ih =>
    by_cases h₀ : n = 0
    · subst n
      rw [show power f 1 = f by ext x; rfl]
      refine ⟨K,hK,?_⟩
      filter_upwards [ball_mem_nhds (0 : E × V) hr] with z hz p q he
      rw [mem_ball,dist_zero_right] at hz
      exact hd p q he z hz.le
    have hn := Nat.pos_of_ne_zero h₀
    let g := power f n
    have he : power f (n+1) = g.trans f := by
      ext x
      exact iterate_succ_apply' (⇑f) n x
    rw [he]
    have hg : ContMDiff I I 1 g := hf.iterate n
    obtain ⟨C,hC,hc⟩ := ih hn
    obtain ⟨A,hA,ha⟩ := hj.uniform_step (h.steps hf)
    obtain ⟨B,hB,hb⟩ := (h.joint_power hf hj hn).uniform_step (h.steps hg)
    refine ⟨K * B ^ α * B + A * C,by positivity,?_⟩
    filter_upwards [hc,hb,h.uniform_chain hg hf,ball_mem_nhds (0 : E × V) (div_pos hr hB)]
      with z hz hbz hchain hball p q hpq
    obtain ⟨t,ht⟩ := F.onto (g (F.π p))
    have hq : f (F.π t) = F.π q := by rw [ht]; exact hpq
    obtain ⟨hnorm,hstep⟩ := hbz p t ht.symm
    rw [mem_ball,dist_zero_right] at hball
    have hsmall : ‖F.step g p t z‖ ≤ r :=
      hstep.trans ((mul_comm _ _).trans_le ((lt_div_iff₀ hB).mp hball).le)
    let X := P.comp (F.D f t q (F.step g p t z))
    let X₀ := P.comp (F.D f t q 0)
    let L := F.D g p t z
    let L₀ := F.D g p t 0
    have bound₁ : ‖(X-X₀).comp L‖ ≤ K * B ^ α * B * ‖z‖ ^ α := by
      have hm : ‖X-X₀‖ ≤ K * ((B * ‖z‖) ^ α) :=
        (hd t q hq _ hsmall).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) hstep hα.le) hK)
      rw [Real.mul_rpow hB.le (norm_nonneg _)] at hm
      apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
      exact (mul_le_mul hm hnorm (norm_nonneg L) (by positivity)).trans_eq (by ring)
    have bound₂ : ‖X₀.comp (L-L₀)‖ ≤ A * C * ‖z‖ ^ α := by
      apply (hP t q hq _).trans
      rw [ContinuousLinearMap.comp_sub,mul_assoc]
      exact mul_le_mul (ha.self_of_nhds t q hq).1 (hz p t ht.symm) (norm_nonneg (P.comp L - P.comp L₀)) hA.le
    rw [hchain p q t ht.symm hq,h.D_trans_zero hg hf ht.symm hq,add_mul]
    change ‖X.comp L - X₀.comp L₀‖ ≤ _
    rw [← sub_add_sub_cancel (X.comp L) (X₀.comp L) (X₀.comp L₀),
      ← ContinuousLinearMap.sub_comp, ← ContinuousLinearMap.comp_sub X₀ L L₀]
    exact (norm_add_le ((X-X₀).comp L) (X₀.comp (L-L₀))).trans (add_le_add bound₁ bound₂)

/-- The full derivative estimate passes to all positive iterates, with
the same exponent. -/
theorem RegularDerivative.iterated (G : F.RegularDerivative f) (h : F.Smooth I)
    (hf : ContMDiff I I 1 f) (hj : F.Joint f) {N : ℕ} (hN : 0 < N) :
    ∃ D : F.RegularDerivative (power f N), D.α = G.α := by
  obtain ⟨C,hC,hc⟩ := projected_power (ContinuousLinearMap.id ℝ (E × V)) h hf hj
    G.positive G.nonneg G.pos G.derivative (fun _ _ _ L =>
      ContinuousLinearMap.opNorm_comp_le _ L) hN
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hc
  refine ⟨⟨min G.r (δ/2), max G.K C,G.α,lt_min G.pos (half_pos hδ),
    hC.trans (le_max_right _ _),G.positive,?_,?_⟩,rfl⟩
  · intro p q he z hz
    have hball : z ∈ ball (0 : E × V) δ := by
      rw [mem_ball,dist_zero_right]
      exact (hz.trans (min_le_right _ _)).trans_lt (half_lt_self hδ)
    exact (hsub hball p q he).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg (norm_nonneg _) _))
  · intro p q
    obtain ⟨O,hO⟩ := G.compare p q
    exact ⟨O,fun x hx hy => (hO x (lt_min_iff.mp hx).1 (lt_min_iff.mp hy).1).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg _))⟩

theorem RegularDerivative.horizontal_power (G : F.RegularDerivative f) (h : F.Smooth I)
    (hf : ContMDiff I I 1 f) (hj : F.Joint f) {N : ℕ} (hN : 0 < N) :
    Nonempty (F.Horizontal (power f N)) := by
  obtain ⟨D,_⟩ := G.iterated h hf hj hN
  exact ⟨D.horizontal⟩

omit [CompactSpace T] [ChartedSpace H M] in
private theorem projected_norm (D L : E × V →L[ℝ] E × V) (hv : ∀ v, (D (0,v)).1 = 0) :
    ‖((ContinuousLinearMap.fst ℝ E V).comp D).comp L‖ ≤
      ‖D‖ * ‖(ContinuousLinearMap.fst ℝ E V).comp L‖ := by
  let P := ContinuousLinearMap.fst ℝ E V
  apply ((P.comp D).comp L).opNorm_le_bound (mul_nonneg (norm_nonneg D) (norm_nonneg (P.comp L)))
  intro z
  change ‖(D (L z)).1‖ ≤ _
  have he : (D (L z)).1 = (D ((L z).1,0)).1 := by
    have hd : L z = ((L z).1,0) + (0,(L z).2) := by simp
    calc
      (D (L z)).1 = (D (((L z).1,0) + (0,(L z).2))).1 := congrArg (fun v => (D v).1) hd
      _ = _ := by rw [map_add,Prod.fst_add,hv,add_zero]
  rw [he,mul_assoc]
  apply (norm_fst_le _).trans
  apply (D.le_opNorm _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg D)
  rw [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
  exact (P.comp L).le_opNorm z

/-- For the horizontal row, invariance of the vertical axis suffices. -/
theorem Horizontal.iterated (G : F.Horizontal f) (h : F.Smooth I)
    (hf : ContMDiff I I 1 f) (hj : F.Joint f)
    (hv : ∀ p q, f (F.π p) = F.π q → ∀ v : V, (F.D f p q 0 (0,v)).1 = 0)
    {N : ℕ} (hN : 0 < N) : ∃ D : F.Horizontal (power f N), D.α = G.α := by
  obtain ⟨C,hC,hc⟩ := projected_power (ContinuousLinearMap.fst ℝ E V) h hf hj
    G.positive G.nonneg G.pos G.derivative (fun p q he L =>
      projected_norm _ L (hv p q he)) hN
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hc
  refine ⟨⟨min G.r (δ/2), max G.K C,G.α,lt_min G.pos (half_pos hδ),
    hC.trans (le_max_right _ _),G.positive,?_,?_⟩,rfl⟩
  · intro p q he z hz
    have hball : z ∈ ball (0 : E × V) δ := by
      rw [mem_ball,dist_zero_right]
      exact (hz.trans (min_le_right _ _)).trans_lt (half_lt_self hδ)
    exact (hsub hball p q he).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg (norm_nonneg _) _))
  · intro p q
    obtain ⟨O,hO⟩ := G.compare p q
    exact ⟨O,fun x hx hy => (hO x (lt_min_iff.mp hx).1 (lt_min_iff.mp hy).1).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg dist_nonneg _))⟩

open Bundle

variable [RiemannianBundle (fun x : M => TangentSpace I x)]
    {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}

omit [CompactSpace T] [RiemannianBundle (fun x : M => TangentSpace I x)] in
private theorem transfer_vertical {x y : M} (he : x = y) {v : TangentSpace I x}
    (hv : v ∈ U x) : tangentSpaceCast I x y v ∈ U y := by
  subst y
  exact hv

/-- One-step horizontal data suffice for every positive iterate when
the tangent subspaces corresponding to the vertical axes are invariant. -/
theorem Horizontal.horizontal_power (G : F.Horizontal f) (A : F.Adapted I S U)
    (h : F.Smooth I) (hf : ContMDiff I I 1 f) (hj : F.Joint f)
    (hv : ∀ x v, v ∈ U x → mfderiv I I f x v ∈ U (f x))
    {N : ℕ} (hN : 0 < N) : Nonempty (F.Horizontal (power f N)) := by
  have hinv (p q : T) (he : f (F.π p) = F.π q) (v : V) : (F.D f p q 0 (0,v)).1 = 0 := by
    have hx := hv _ _ ((A.vertical p (0,v)).mpr rfl)
    have hy := transfer_vertical (U := U) he hx
    rwa [h.derivative hf he,A.vertical] at hy
  obtain ⟨D,_⟩ := G.iterated h hf hj hinv hN
  exact ⟨D⟩

end OneSided.FrameAtlas
