module

public import OneSided.Rescale
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Source balls from local speeds

On a leaf with minimizing segments the local Lipschitz bounds for a real
function give a global bound with the same constant. Two truncated distance
functions let us apply this fact although speed estimates are only known in
a closed ball. For the upper estimate use a cone vanishing at the boundary
of that ball. For the lifting estimate cap the distance at the ball radius
before applying the local lower speed bound.
-/

@[expose] public section

open Metric Set Filter
open scoped Topology

namespace OneSided

variable {S Z : Type*} [MetricSpace S] [MetricSpace Z]

private theorem min_sub_min_bound {a b c d r : ℝ} (hab : a - b ≤ r)
    (hcd : c - d ≤ r) : min a c - min b d ≤ r := by
  rcases le_total b d with h | h
  · rw [min_eq_left h]
    exact (sub_le_sub_right (min_le_left a c) b).trans hab
  · rw [min_eq_right h]
    exact (sub_le_sub_right (min_le_right a c) d).trans hcd

/-- A local upper speed bound on a doubled ball suffices at its center.
Taking the minimum with a cone permits global comparison along a segment
without requiring local bounds outside the larger ball. -/
theorem centered_upper (hz : HasSegments Z) (f : Z → S) (w : Z) {h R : ℝ}
    (hpos : 0 ≤ h)
    (hlocal : ∀ z ∈ closedBall w R, ∀ c : ℝ, h < c →
      ∃ U : Set Z, IsOpen U ∧ z ∈ U ∧
        ∀ p ∈ U, ∀ q ∈ U, dist (f p) (f q) ≤ c * dist p q)
    {z : Z} (hsmall : 2 * dist z w < R) :
    dist (f z) (f w) ≤ h * dist z w := by
  have hlim : Tendsto (fun c : ℝ => c * dist z w) (𝓝[>] h) (𝓝 (h * dist z w)) :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const _
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with c hc
  have hp : 0 < c := hpos.trans_lt (show h < c from hc)
  let cone : Z → ℝ := fun p => c * (R - dist p w)
  let v : Z → ℝ := fun p => min (dist (f p) (f w)) (cone p)
  have hcone (p q : Z) : cone p - cone q ≤ c * dist p q := by
    unfold cone
    rw [← mul_sub]
    apply mul_le_mul_of_nonneg_left _ hp.le
    linarith only [dist_triangle q p w, dist_comm q p]
  have hloc (u : Z) : ∃ U : Set Z, IsOpen U ∧ u ∈ U ∧
      ∀ p ∈ U, ∀ q ∈ U, v p - v q ≤ c * dist p q := by
    by_cases hu : u ∈ closedBall w R
    · obtain ⟨U,hU,hmem,hl⟩ := hlocal u hu c hc
      refine ⟨U,hU,hmem,fun p h₁ q h₂ => min_sub_min_bound ?_ (hcone p q)⟩
      exact (sub_le_iff_le_add.mpr (dist_triangle (f p) (f q) (f w))).trans (hl p h₁ q h₂)
    · have hzero (p : Z) (hp' : p ∈ (closedBall w R)ᶜ) : v p = cone p := by
        have hneg : R < dist p w := lt_of_not_ge hp'
        have hc' := mul_nonpos_of_nonneg_of_nonpos hp.le (sub_nonpos.mpr hneg.le)
        exact min_eq_right (hc'.trans dist_nonneg)
      refine ⟨_, isClosed_closedBall.isOpen_compl, hu, ?_⟩
      intro p h₁ q h₂
      rw [hzero p h₁, hzero q h₂]
      exact hcone p q
  have hv := hz.global_bound hp.le hloc z w
  have hw : v w ≤ 0 := (min_le_left _ _).trans_eq (dist_self _)
  have hcone' : c * dist z w < cone z :=
    mul_lt_mul_of_pos_left (by linarith only [hsmall]) hp
  exact (min_le_iff.mp ((sub_le_iff_le_add.mp hv).trans
    (add_le_of_nonpos_right hw))).resolve_right hcone'.not_ge

/-- A local lower speed bound for the inverse map gives control of the
lifted distance from the center, capped at the radius of validity. -/
theorem capped_lift (hs : HasSegments S) (F : S ≃ₜ Z) (x : S) {l R : ℝ}
    (hl : 0 < l) (hR : 0 ≤ R)
    (hlocal : ∀ z ∈ closedBall (F x) R, ∀ c : ℝ, c < l →
      ∃ U : Set Z, IsOpen U ∧ z ∈ U ∧
        ∀ p ∈ U, ∀ q ∈ U, c * dist p q ≤ dist (F.symm p) (F.symm q))
    (y : S) : l * min (dist (F y) (F x)) R ≤ dist y x := by
  have hlim : Tendsto (fun c : ℝ => c * min (dist (F y) (F x)) R)
      (𝓝[<] l) (𝓝 (l * min (dist (F y) (F x)) R)) :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const _
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hl)]
    with c hc hp
  have hp' : 0 ≤ c := (show 0 < c from hp).le
  let v : S → ℝ := fun p => c * min (dist (F p) (F x)) R
  have hloc (u : S) : ∃ U : Set S, IsOpen U ∧ u ∈ U ∧
      ∀ p ∈ U, ∀ q ∈ U, v p - v q ≤ 1 * dist p q := by
    by_cases hu : F u ∈ closedBall (F x) R
    · obtain ⟨U,hU,hmem,hbound⟩ := hlocal (F u) hu c hc
      refine ⟨F ⁻¹' U,hU.preimage F.continuous,hmem,?_⟩
      intro p h₁ q h₂
      have hloc' := hbound _ h₁ _ h₂
      simp only [F.symm_apply_apply] at hloc'
      unfold v
      rw [← mul_sub, one_mul]
      refine (mul_le_mul_of_nonneg_left (min_sub_min_bound ?_ ?_) hp').trans hloc'
      · exact sub_le_iff_le_add.mpr (dist_triangle _ _ _)
      · rw [sub_self]
        exact dist_nonneg
    · let U := F ⁻¹' (closedBall (F x) R)ᶜ
      have hout (p : S) (hp'' : p ∈ U) : v p = c * R :=
        congrArg (c * ·) (min_eq_right
          (lt_of_not_ge (show ¬dist (F p) (F x) ≤ R from hp'')).le)
      refine ⟨U, isClosed_closedBall.isOpen_compl.preimage F.continuous, hu, ?_⟩
      intro p h₁ q h₂
      rw [hout p h₁, hout q h₂, sub_self, one_mul]
      exact dist_nonneg
  have hv := hs.global_bound zero_le_one hloc y x
  have hx : v x = 0 := by simp [v, min_eq_left hR]
  rwa [hx, sub_zero, one_mul] at hv

namespace Charts

variable {d : ℕ} {D : ℕ → ℝ} {G : Charts d D}

/-- Local metric and derivative input on a fixed larger plaque. The
speeds are those of `F.symm`, the forward iterate. At any point, any
strict relaxation of its two speeds works on a neighborhood. The radii
and the determinant at the center are independent of the point. -/
structure Distortion.LiftData (B : G.Distortion) (j k : ℕ)
    (F : S ≃ₜ Z) (x : S) where
  J : ℝ
  R : ℝ
  gap_margin : 2 * (G.H * G.ρ₀) < R
  radius_margin : ∀ n, Real.exp (B.L / (1 - B.q)) * G.δ n < R
  lower : Z → ℝ
  upper : Z → ℝ
  lower_cont : ContinuousOn lower (closedBall (F x) R)
  upper_cont : ContinuousOn upper (closedBall (F x) R)
  sample : ∀ z ∈ closedBall (F x) R,
    SmoothDynamics.JacobianSample k B.L B.q (D j) J (lower z) (upper z)
  speeds : ∀ z ∈ closedBall (F x) R, ∀ l h : ℝ, l < lower z → upper z < h →
    ∃ U : Set Z, IsOpen U ∧ z ∈ U ∧ ∀ p ∈ U, ∀ q ∈ U,
      l * dist p q ≤ dist (F.symm p) (F.symm q) ∧
      dist (F.symm p) (F.symm q) ≤ h * dist p q

namespace Distortion.LiftData

variable {B : G.Distortion} {j k : ℕ} {F : S ≃ₜ Z} {x : S}
  (P : B.LiftData j k F x)

/-- A speed lower bound on the plaque controls every lifted source ball
strictly inside the comparison radius, including its boundary. -/
theorem lift_closed (hs : HasSegments S) {l : ℝ} (hl : 0 < l)
    (hmin : ∀ z ∈ closedBall (F x) P.R, l ≤ P.lower z)
    {a r : ℝ} (ha : 0 < a) (har : a < P.R) (hr : r ≤ a * l) :
    MapsTo F (closedBall x r) (closedBall (F x) a) := by
  intro y hy
  have hb : l * min (dist (F y) (F x)) P.R ≤ dist y x := by
    apply capped_lift hs F x hl (ha.le.trans har.le) _ y
    intro z hz c hc
    obtain ⟨U,ho,hu,h⟩ := P.speeds z hz c (P.upper z + 1)
      (hc.trans_le (hmin z hz)) (lt_add_one _)
    exact ⟨U,ho,hu,fun p hp q hq => (h p hp q hq).1⟩
  have h := hb.trans ((mem_closedBall.mp hy).trans hr)
  rw [mul_comm a l] at h
  exact (min_le_iff.mp (le_of_mul_le_mul_left h hl)).resolve_right har.not_ge

/-- Estimate the distance to the original closed set by following a
shortest segment from the pulled-back center to the transformed set. -/
theorem gap_bound [ProperSpace Z] (hz : HasSegments Z) {h : ℝ} (hp : 0 ≤ h)
    (hmax : ∀ z ∈ closedBall (F x) P.R, P.upper z ≤ h)
    {A : Set S} (hA : IsClosed A) (hne : A.Nonempty)
    (hg : infDist (F x) (F '' A) ≤ G.H * G.ρ₀) :
    infDist x A ≤ infDist (F x) (F '' A) * h := by
  obtain ⟨z,hzA,hzdist⟩ := (F.isClosedMap A hA).exists_infDist_eq_dist (hne.image F) (F x)
  have hsmall : 2 * dist z (F x) < P.R := by
    rw [dist_comm, ← hzdist]
    exact (mul_le_mul_of_nonneg_left hg (by norm_num : (0:ℝ) ≤ 2)).trans_lt P.gap_margin
  have hdist : dist (F.symm z) (F.symm (F x)) ≤ h * dist z (F x) := by
    apply centered_upper hz F.symm (F x) hp _ hsmall
    intro p hp' c hc
    obtain ⟨U,ho,hu,h'⟩ := P.speeds p hp' (P.lower p - 1) c
      (sub_lt_self _ one_pos) ((hmax p hp').trans_lt hc)
    exact ⟨U,ho,hu,fun a ha b hb => (h' a ha b hb).2⟩
  have hm : F.symm z ∈ A := by
    obtain ⟨y,hy,rfl⟩ := hzA
    rwa [F.symm_apply_apply]
  rw [F.symm_apply_apply, dist_comm (F.symm z), dist_comm z, ← hzdist, mul_comm h] at hdist
  exact (infDist_le_dist_of_mem hm).trans hdist

include P in
/-- The speed extrema may occur at different points. Both samples are
compared to the same center determinant. -/
theorem probe [ProperSpace Z] (hs : HasSegments S) (hz : HasSegments Z)
    {A : Set S} {t : ℝ} (hA : IsClosed A) (hne : A.Nonempty)
    (ht : t ≤ infDist x A) (hg : infDist (F x) (F '' A) ≤ G.H * G.ρ₀) :
    ∃ J l h a b : ℝ, 0 < J ∧
      SmoothDynamics.JacobianSample k B.L B.q (D j) J l a ∧
      SmoothDynamics.JacobianSample k B.L B.q (D j) J b h ∧
      0 ≤ h ∧ t ≤ infDist (F x) (F '' A) * h ∧
      ∀ (n : ℕ) (r : ℝ), 0 < r →
        r ≤ Real.exp (B.L / (1 - B.q)) * G.δ n * l →
        MapsTo F (closedBall x r) (closedBall (F x) (Real.exp (B.L / (1 - B.q)) * G.δ n)) := by
  have hR : 0 < P.R := (mul_pos (Real.exp_pos _) (G.delta_pos 0)).trans (P.radius_margin 0)
  have hball : (closedBall (F x) P.R).Nonempty := ⟨F x, mem_closedBall_self hR.le⟩
  obtain ⟨p,hp,hmin⟩ := (isCompact_closedBall _ _).exists_isMinOn hball P.lower_cont
  obtain ⟨q,hq,hmax⟩ := (isCompact_closedBall _ _).exists_isMaxOn hball P.upper_cont
  have sp := P.sample p hp
  have sq := P.sample q hq
  have hJ := sp.positive
  have hd := zero_lt_one.trans_le (G.lower j)
  have hl : 0 < P.lower p :=
    lt_of_lt_of_le (by positivity) (sp.compare B.nonneg B.rate B.contracting (G.lower j)).1
  have hu : 0 ≤ P.upper q := by
    obtain ⟨a,_,_,_,_,ha,_⟩ := sq
    exact (Real.exp_pos _).le.trans ha
  refine ⟨P.J, P.lower p, P.upper q, P.upper p, P.lower q, hJ, sp, sq, hu,
    ht.trans (P.gap_bound hz hu (fun _ hz' => hmax hz') hA hne hg), ?_⟩
  intro n r _ hr
  exact P.lift_closed hs hl (fun _ hp' => hmin hp') (mul_pos (Real.exp_pos _) (G.delta_pos n))
    (P.radius_margin n) hr

end Distortion.LiftData
end Charts
end OneSided
