module

public import OneSided.HausdorffArea

/-!
# Pointwise upper slopes also suffice for the bracket estimate

The neighborhood in a slope estimate may depend on its center. Uniform
control of the slope along a short minimizing path gives an estimate
between its endpoints by continuous induction. Thus differentiability
at each point suffices without strict differentiability.
-/

@[expose] public section
open Set Metric Filter Function MeasureTheory Topology unitInterval
namespace OneSided

variable {M : Type} [MetricSpace M]

private theorem bound_interval (c : I → M) (hc : Continuous c) {L : ℝ}
    (h : ∀ s, ∀ᶠ t in 𝓝 s, dist (c s) (c t) ≤ L * dist s t)
    (s t : I) : dist (c s) (c t) ≤ L * dist s t := by
  suffices ∀ a b : I, a ≤ b → dist (c a) (c b) ≤ L * dist a b by
    rcases le_total s t with hst | hts
    · exact this s t hst
    rw [dist_comm,dist_comm s t]
    exact this t s hts
  intro a b hab
  let V := {u : I | dist (c a) (c u) ≤ L * dist a u}
  have hv : IsClosed V := isClosed_le (continuous_const.dist hc)
    (continuous_const.mul (continuous_const.dist continuous_id))
  suffices Icc a b ⊆ V from this (right_mem_Icc.mpr hab)
  apply (hv.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin
  · simp [V]
  intro x hx
  have hx' := hx.1
  change dist (c a) (c x) ≤ L * dist a x at hx'
  filter_upwards [(h x).filter_mono nhdsWithin_le_nhds,
    (self_mem_nhdsWithin : Ioi x ∈ 𝓝[>] x)] with y hy hxy
  have ha : (a : ℝ) ≤ x := hx.2.1
  have hxy' : (x : ℝ) ≤ y := (mem_Ioi.mp hxy).le
  apply (dist_triangle _ (c x) _).trans
  apply (add_le_add hx' hy).trans
  rw [← mul_add]
  have he : dist a x + dist x y = dist a y := by
    simp only [Subtype.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ha),
      abs_of_nonpos (sub_nonpos.mpr hxy'),abs_of_nonpos (sub_nonpos.mpr (ha.trans hxy'))]
    ring
  rw [he]

variable [CompactSpace M] {g : M ≃ₜ M} {A : PathAtlas g} {U : PathAtlas g.symm}

/-- On any fixed bounded reach relation, small ambient distance implies
small intrinsic distance, uniformly in both endpoints. -/
theorem PathAtlas.short_of_bounded (A : PathAtlas g) (R : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ δ > (0 : ℝ), ∀ x y, Reach g A.θ R x y → dist x y < δ → y ∈ A.disk x r := by
  have ht : Tendsto (fun n : ℕ => A.θ^n * R) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one A.nonneg A.lt).mul_const R
  obtain ⟨n,hn⟩ := (ht.eventually_lt_const A.radius_pos).exists
  have hL := mul_pos (pow_pos (zero_lt_one.trans_le A.H_ge) n) A.C_pos
  obtain ⟨δ,hδ,hh⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous (g.continuous.iterate n))
    (min (min A.δ A.γ) (r/(A.H^n*A.C)))
    (lt_min (lt_min A.small_pos A.radius_pos) (div_pos hr hL))
  refine ⟨δ,hδ,fun x y h hxy => ?_⟩
  have hc : g^[n] y ∈ orbitCore g A.γ (g^[n] x) := by
    intro j
    rw [← iterate_add_apply,← iterate_add_apply]
    have hd := h.symm.estimate (j+n)
    rw [pow_add,mul_assoc] at hd
    exact hd.trans ((mul_le_of_le_one_left (mul_nonneg (pow_nonneg A.nonneg _) h.nonneg)
      (pow_le_one₀ A.nonneg A.lt.le)).trans hn.le)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (hh hxy)
  have hs := OrbitLeaf.core_pullback A n (A.core_center _) hc h₁
  rw [(show LeftInverse (⇑g.symm) (⇑g) from g.left_inv).iterate n,
    (show LeftInverse (⇑g.symm) (⇑g) from g.left_inv).iterate n] at hs
  exact ⟨A.asymptotic h,(A.leafDist_le hs).trans_lt
    ((mul_comm _ _).trans_lt ((lt_div_iff₀ hL).mp h₂))⟩

namespace LocalRectangle

open OrbitLeaf

/-- In the slope test the first point is fixed and the second point
tends to it within its stable leaf. -/
def ShortSlopes (B : LocalRectangle A U) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ x y (z : OrbitLeaf A x), dist y z.pt < B.ε → B.meet y z.pt ∈ U.disk z.pt δ →
      ∀ᶠ p in 𝓝 z,
        dist (B.meet y z.pt) (B.meet y p.pt) ≤ (1 + ε) * dist z.pt p.pt

variable {B : LocalRectangle A U}

theorem ShortSlopes.intrinsic (h : B.ShortSlopes) {ε : ℝ} (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧
      ∀ x y (z : OrbitLeaf A x), dist y z.pt < B.ε → B.meet y z.pt ∈ U.disk z.pt η →
        ∀ᶠ p : OrbitLeaf A x × OrbitLeaf A x in 𝓝 (z,z),
          dist (B.lift y p.1) (B.lift y p.2) ≤ (1 + ε) * dist p.1 p.2 := by
  obtain ⟨δ,hδ,hsec⟩ := h ε he
  obtain ⟨η,hη,hh⟩ := U.short_of_bounded B.r hδ
  refine ⟨η,hη,fun x y z hz hu => ?_⟩
  have ht : dist z.pt (B.lift y z).pt < η := by
    rw [B.lift_pt hz.le]
    exact (U.ambient_dist _ _ hu.1).trans_lt hu.2
  have hn : ∀ᶠ p in 𝓝 z, dist y p.pt < B.ε ∧ dist p.pt (B.lift y p).pt < η :=
    ((continuous_const.dist continuous_pt).continuousAt.eventually_lt_const hz).and
      ((continuous_pt.continuousAt.dist
        (continuous_pt.continuousAt.comp (B.lift_continuousAt hz))).eventually_lt_const ht)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hn
  have hnear := ball_mem_nhds z (show 0 < r / 3 by positivity)
  filter_upwards [prod_mem_nhds hnear hnear] with p hp
  obtain ⟨c,hc,ha,hb,hpath⟩ := (p.1.least_ambient_speed p.2).1
  have him (s : I) : dist y (c s).pt < B.ε ∧ dist (c s).pt (B.lift y (c s)).pt < η := by
    apply hball
    have hst := subarc_bound c hc hpath s 0
    rw [ha,Subtype.dist_eq,Real.dist_eq,show ((0 : I) : ℝ) = 0 from rfl,sub_zero,
      abs_of_nonneg s.property.1] at hst
    have hsp := hst.trans (mul_le_of_le_one_right dist_nonneg s.property.2)
    apply mem_ball.mpr
    linarith only [hsp,dist_triangle_right p.1 p.2 z,dist_triangle (c s) p.1 z,
      mem_ball.mp hp.1,mem_ball.mp hp.2]
  let F (s : I) := B.lift y (c s)
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun s =>
    (B.lift_continuousAt (him s).1).comp hc.continuousAt
  have hs (s : I) : ∀ᶠ t in 𝓝 s,
      dist (F s).pt (F t).pt ≤ (1+ε) * dist p.1 p.2 * dist s t := by
    obtain ⟨h₁,h₂⟩ := him s
    rw [B.lift_pt h₁.le] at h₂
    have h₃ := hh _ _ (B.spec y _ h₁.le).2 h₂
    filter_upwards [(hc.tendsto s).eventually (hsec x y _ h₁ h₃)] with t ht
    unfold F
    rw [B.lift_pt h₁.le,B.lift_pt (him t).1.le,mul_assoc]
    exact ht.trans (mul_le_mul_of_nonneg_left (hpath s t) (by positivity))
  have hd := dist_le_of_ambient_path F hF
    (bound_interval (fun s => (F s).pt) (continuous_pt.comp hF) hs)
  unfold F at hd
  rwa [ha,hb] at hd

variable [MeasurableSpace M] [BorelSpace M] {d : ℕ}

theorem ShortSlopes.areaBound (h : B.ShortSlopes) (D : A.HausdorffDisks d) :
    B.inner.AreaBound D.volumes.total :=
  B.intrinsic_areaBound D (fun _ he => h.intrinsic he)

end LocalRectangle
end OneSided
