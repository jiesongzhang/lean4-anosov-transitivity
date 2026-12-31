module

public import OneSided.ProductCoverDeck

/-!
# Near-linear control of the stable leg

The arbitrary exponent of a stable transport is applied after bounding
the other leg by a fixed polynomial. A lift of a continuous base map is
also large-scale Lipschitz in the path metric.
-/

@[expose] public section

open Function Filter Set Metric Topology Real
open scoped unitInterval
namespace OneSided.ProductCover.Total

variable {M : Type} [MetricSpace M] [CompactSpace M] {g : M ≃ₜ M}
  {A : PathAtlas g} {U : PathAtlas g.symm} {h : Continuation A U}
  {hs : Dynamics.HasTwoSidedShadowing g} {x : M} {r : ℝ}

theorem stable_almost_linear (hr : 0 < r) (Q : Quantitative A U r)
    (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ e w : Total h hs x, e.ds w ≤ C * (1 + dist e w) ^ (1+ε) := by
  obtain ⟨B,-⟩ := LocalRectangle.exists_small A U hs zero_lt_one
  obtain ⟨R,hR⟩ := LocalRectangle.exists_small A U hs (lt_min B.step_pos hr)
  obtain ⟨K,q,hK,hq,H⟩ := h.polynomial_along hs hr Q
  obtain ⟨L,hL,hS⟩ := h.stable_projection B R (hR.le.trans (min_le_left _ _))
    (hR.le.trans (min_le_right _ _)) Q (div_pos he hq)
  refine ⟨L * (1+K)^(ε/q),by positivity,?_⟩
  intro e w
  obtain ⟨γ,hγ,h₀,h₁,hstep⟩ := segments h hs hr Q x e w
  let η := (coords h hs x) ∘ γ
  let D := dist e w
  have hD : 0 ≤ D := dist_nonneg
  have Hη : h.Arc η D := by
    refine ⟨(coords h hs x).continuous.comp hγ,hD,?_⟩
    intro s t
    apply ((γ s).projected _).trans
    rw [Subtype.dist_eq,Real.dist_eq]
    rcases le_total s t with hst | hst
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (show (s : ℝ) ≤ t from hst))]
      exact hstep _ _ hst
    · rw [dist_comm (γ s),abs_of_nonneg (sub_nonneg.mpr (show (t : ℝ) ≤ s from hst))]
      exact hstep _ _ hst
  have hm := one_le_rpow (le_add_of_nonneg_right hD) hq.le
  have ht := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hK.le) hm
  have hu (s t) : 1 + h.du (η s) (η t) ≤ (1 + K) * (1 + D) ^ q := by
    rw [add_mul,one_mul]
    exact add_le_add hm ((le_add_of_nonneg_right ((γ t).ds_nonneg (γ s))).trans (H Hη s t))
  have hh := (le_add_of_nonneg_left zero_le_one).trans (hS Hη ht hu 0 1)
  change (γ 0).ds (γ 1) ≤ _ at hh
  rw [h₀,h₁,mul_rpow (by positivity) (by positivity),
    ← rpow_mul (by positivity),mul_div_cancel₀ _ hq.ne'] at hh
  apply hh.trans_eq
  rw [rpow_add (by positivity),rpow_one]
  unfold D
  ring

theorem lift_linear (hr : 0 < r) (Q : Quantitative A U r)
    {f : M ≃ₜ M} {G : Total h hs x ≃ₜ Total h hs x} (hG : Semiconj proj G f) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ e w, dist (G e) (G w) ≤ H * (1 + dist e w) := by
  obtain ⟨K,hK⟩ := finite_lifts hr Q (fun _ : Unit => f) (fun _ => f.continuous)
    (fun _ => G) (fun _ => G.continuous) (fun _ => hG) 1
  refine ⟨max 1 K,le_max_left _ _,?_⟩
  intro e w
  obtain ⟨γ,_,h₀,h₁,hstep⟩ := segments h hs hr Q x e w
  have speed (s t : I) : dist (γ s) (γ t) ≤ dist e w * dist s t := by
    rw [Subtype.dist_eq,Real.dist_eq]
    rcases le_total s t with hst | hst
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (show (s : ℝ) ≤ t from hst))]
      exact hstep _ _ hst
    · rw [dist_comm (γ s),abs_of_nonneg (sub_nonneg.mpr (show (t : ℝ) ≤ s from hst))]
      exact hstep _ _ hst
  have hb := subdivide (dist_nonneg (x := e) (y := w)) zero_lt_one
    (zero_le_one.trans (le_max_left 1 K)) (G ∘ γ)
    (fun s t ht => (hK () _ _ ((speed s t).trans ht)).trans (le_max_right _ _)) 0 1
  simpa only [comp_apply,h₀,h₁,div_one,mul_comm (max 1 K)] using hb

end OneSided.ProductCover.Total
