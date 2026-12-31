module

public import OneSided.ProductCoverTotal
public import OneSided.ProductCoverSegments

/-!
# Local isometry and minimizing segments upstairs

On each sufficiently short pair the lifted distance equals the base
distance. The proof lifts a minimizing base path on a single section.
Conversely the unit projected speed bounds the lifted speed on every
subinterval. Properness then yields minimizing segments upstairs.
-/

@[expose] public section

open Function Filter Set Metric Topology
open scoped unitInterval
namespace OneSided.ProductCover

section General

variable {E M : Type*} [MetricSpace E] [MetricSpace M] {p : E → M}

theorem LiftCost.interval {γ : ℝ → E} (hc : Continuous γ)
    (hs : ∀ s t, dist (p (γ s)) (p (γ t)) ≤ dist s t) (a b : ℝ) :
    LiftCost p (γ a) (γ b) (dist a b) := by
  have step (s t : ℝ) (hst : s ≤ t) : LiftCost p (γ s) (γ t) (dist s t) := by
    refine ⟨dist_nonneg,fun u => γ (u+s),hc.comp (continuous_id.add continuous_const),
      by simp,?_,fun u v => (hs _ _).trans_eq (by rw [dist_add_right])⟩
    rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hst)]
    simp
  rcases le_total a b with h | h
  · exact step a b h
  rw [dist_comm]
  exact (step b a h).symm

theorem Sections.lift_segment (S : Sections p) (hm : HasSegments M)
    (x : E) (y : M) (hd : dist (p x) y < S.radius) :
    LiftCost p x (S.lift x y) (dist (p x) y) := by
  obtain ⟨γ,hγ⟩ := hm.radial y (p x)
  let η := fun t : ℝ => γ (max 0 t)
  have h₀ : η 0 = p x := by simpa only [η,max_self] using hγ.start
  have h₁ : η (dist (p x) y) = y := hγ.stop (le_max_right _ _)
  have hl : LipschitzWith 1 η := by
    simpa only [one_mul,η,comp_def,id_eq] using hγ.lip.comp ((LipschitzWith.id (α := ℝ)).const_max 0)
  have hsub (t) : η t ∈ ball (p x) S.radius := by
    rw [mem_ball]
    apply lt_of_le_of_lt _ hd
    by_cases ht : dist (p x) y ≤ max 0 t
    · exact (congrArg (fun z => dist z (p x)) (hγ.stop ht)).trans_le (dist_comm _ _).le
    have hh := hγ.lip.dist_le_mul (max 0 t) 0
    rw [hγ.start,NNReal.coe_one,one_mul,Real.dist_eq,sub_zero,abs_of_nonneg (le_max_left _ _)] at hh
    exact hh.trans (not_le.mp ht).le
  refine ⟨dist_nonneg,S.lift x ∘ η,(S.continuous x).comp_continuous hl.continuous hsub,
    by rw [comp_apply,h₀,S.center],by rw [comp_apply,h₁],?_⟩
  intro s t
  rw [comp_apply,comp_apply,S.right x _ (hsub s),S.right x _ (hsub t)]
  simpa using hl.dist_le_mul s t

theorem Sections.length_eq_dist (S : Sections p) (H : FiniteLength p) (hm : HasSegments M)
    {x y : E} (hd : length p x y < S.radius) : length p x y = dist (p x) (p y) := by
  apply le_antisymm _ (H.lower x y)
  have hl := (S.lift_segment hm x (p y) ((H.lower x y).trans_lt hd)).upper
  rwa [S.sheet H hd] at hl

end General

namespace Total

variable {M : Type} [MetricSpace M] [CompactSpace M] {g : M ≃ₜ M}
  {A : PathAtlas g} {U : PathAtlas g.symm} (h : Continuation A U)
  (hs : Dynamics.HasTwoSidedShadowing g) {r : ℝ}

/-- One radius works simultaneously at all lifts. -/
theorem local_isometry (hm : HasSegments M) (x : M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e : Total h hs x, (∀ v ∈ ball e δ, ∀ w ∈ ball e δ, dist v.proj w.proj = dist v w) ∧
      proj '' ball e δ = ball e.proj δ := by
  let F := h.uniformSections hs x
  let H := h.finite hs x
  refine ⟨F.radius/2,half_pos F.pos,fun e => ⟨?_,?_⟩⟩
  · intro v hv w hw
    have hnear : dist v w < F.radius := (dist_triangle_right _ _ e).trans_lt
      ((add_lt_add (mem_ball.mp hv) (mem_ball.mp hw)).trans_eq (add_halves _))
    exact (F.length_eq_dist H hm (x := v.plane) (y := w.plane) hnear).symm
  ext y
  constructor
  · rintro ⟨w,hw,rfl⟩
    exact mem_ball.mpr ((w.projected e).trans_lt (mem_ball.mp hw))
  intro hy
  have hd := (mem_ball.mp hy).trans (half_lt_self F.pos)
  let w := F.lift e.plane y
  have hw := F.lift_segment hm e.plane y ((dist_comm _ _).trans_lt hd)
  refine ⟨mk w,mem_ball.mpr ?_,F.right _ _ (mem_ball.mpr hd)⟩
  rw [dist_comm]
  exact hw.upper.trans_lt ((dist_comm _ _).trans_lt (mem_ball.mp hy))

/-- In the lifted metric there are actual minimizing segments. -/
theorem segments (hr : 0 < r) (Q : Quantitative A U r) (x : M) :
    HasSegments (Total h hs x) := by
  let _ := proper h hs hr Q x
  apply segments_of_slack
  intro e w ε hε
  obtain ⟨D,⟨hD,γ,hγ,h₀,h₁,speed⟩,hd⟩ := (h.finite hs x).approx
    (show length (h.project x) e.plane w.plane < dist e w + ε from lt_add_of_pos_right _ hε)
  refine ⟨fun t => mk (γ (D*t)),?_,?_,?_⟩
  · change mk (γ (D * 0)) = e
    rw [mul_zero,h₀]
  · change mk (γ (D * 1)) = w
    rw [mul_one,h₁]
  intro s t
  apply (LiftCost.interval hγ speed (D*s) (D*t)).upper.trans
  rw [Real.dist_eq,← mul_sub,abs_mul,abs_of_nonneg hD,← Real.dist_eq,← Subtype.dist_eq]
  apply (mul_le_mul_of_nonneg_right hd.le dist_nonneg).trans
  rw [add_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_right hε.le (interval_dist s t))

end Total
end OneSided.ProductCover
