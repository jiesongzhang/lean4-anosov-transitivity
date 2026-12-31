module

public import OneSided.ProductCoverArcs

/-!
# Polynomial global product structure along every projected-speed arc

Use the exact stable supremum and an explicit upper bound for the
unstable supremum. The constants are uniform in the basepoint, lift,
and path. In particular we do not postulate an auxiliary lifted
product structure or its small projection estimates.
-/

@[expose] public section

open Function Filter Set Metric Topology Real
open scoped unitInterval
namespace OneSided.ProductCover.Continuation

variable {M : Type} [MetricSpace M] [CompactSpace M] {g : M ≃ₜ M}
  {A : PathAtlas g} {U : PathAtlas g.symm} {r : ℝ} (h : Continuation A U)

/-- Project successive short chords to the horizontal through
the same point of the path. -/
theorem stable_projection (B R : LocalRectangle A U) (hd : R.r ≤ B.stepSize)
    (hr : R.r ≤ r) (Q : Quantitative A U r) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : M} {γ : I → Plane A U x} {D T : ℝ},
      h.Arc γ D → 1 ≤ T → (∀ s t, 1 + h.du (γ s) (γ t) ≤ T) →
        ∀ s t, 1 + h.ds (γ s) (γ t) ≤ C * (1 + D) * T ^ ε := by
  obtain ⟨K,hK,H⟩ := h.legs Q he
  let ξ := R.ε/2
  have hξ : 0 < ξ := half_pos R.pos
  refine ⟨1 + (1 + 1/ξ) * K,by positivity,?_⟩
  intro x γ D T hγ hT hU s t
  have hD := hγ.nonneg
  have ht := zero_lt_one.trans_le hT
  have step (a b : I) (hab : D * dist a b ≤ ξ) :
      dist (h.horizontal (γ s).2 (γ a).1) (h.horizontal (γ s).2 (γ b).1) ≤ K * T^ε := by
    have near (u) (hu : u ∈ uIcc a b) :
        dist (h.project x (γ u)) (h.project x (γ a)) < R.ε :=
      (hγ.speed u a).trans_lt ((mul_le_mul_of_nonneg_left (subarc hu) hD).trans_lt
        (hab.trans_lt (half_lt_self R.pos)))
    have ha := (h.local_legs B R hd hγ.continuous near).1.trans hr
    have hn : 0 ≤ h.du (γ a) (γ s) := by rw [h.du_eq B]; exact dist_nonneg
    exact (H (γ a) (γ b) (γ s) ha).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow (add_nonneg zero_le_one hn) (hU a s) he.le) hK.le)
  have hf := subdivide hD hξ (by positivity : 0 ≤ K * T ^ ε)
    (fun a => h.horizontal (γ s).2 (γ a).1) step s t
  have hc : 1 + D / ξ ≤ (1 + 1/ξ) * (1+D) := by
    have hh := add_nonneg hD (one_div_pos.mpr hξ).le
    exact (le_add_of_nonneg_right hh).trans_eq (by ring)
  calc
    _ ≤ (1+D) * T^ε + ((1+1/ξ)*(1+D)) * (K*T^ε) :=
      add_le_add (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hD)
        (one_le_rpow hT he.le)) (hf.trans (mul_le_mul_of_nonneg_right hc (by positivity)))
    _ = _ := by ring

/-- Proposition 7.2 in path form. The only inputs are a shadowing
scale and the quantitative transport on one disk size. -/
theorem polynomial_along (hs : Dynamics.HasTwoSidedShadowing g)
    (hr : 0 < r) (Q : Quantitative A U r) :
    ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ ∀ {x : M} {γ : I → Plane A U x} {D : ℝ},
      h.Arc γ D → ∀ s t, h.du (γ s) (γ t) + h.ds (γ t) (γ s) ≤ C * (1+D)^q := by
  obtain ⟨B,-⟩ := LocalRectangle.exists_small A U hs zero_lt_one
  obtain ⟨R,hR⟩ := LocalRectangle.exists_small A U hs (lt_min B.step_pos hr)
  have hd := hR.le.trans (min_le_left _ _)
  obtain ⟨K,p,hK,hp,hU⟩ := h.unstable_projection B
  let ε := (1/2 : ℝ) / p
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨L,hL,hS⟩ := h.stable_projection B R hd (hR.le.trans (min_le_right _ _)) Q he
  obtain ⟨C,q,hC,hq,H⟩ := polynomial_of_cross_bounds hL hK hp he (div_mul_cancel₀ _ hp.ne')
  refine ⟨C,q,hC,hq,?_⟩
  intro x γ D hγ s t
  let V := range (fun p : I × I => 1 + h.ds (γ p.1) (γ p.2))
  let S := sSup V
  have hb := h.stable_range B R hd hγ.continuous
  have bound (a b : I) : 1 + h.ds (γ a) (γ b) ≤ S :=
    le_csSup hb (mem_range_self (f := fun p : I × I => 1 + h.ds (γ p.1) (γ p.2)) (a,b))
  have h1 : 1 ≤ S := (le_add_of_nonneg_right dist_nonneg).trans (bound t t)
  let T := K * (1 + D) * S^p
  have ht (a b) : 1 + h.du (γ a) (γ b) ≤ T := hU hγ h1 bound a b
  have h2 : 1 ≤ T := by
    apply le_trans _ (ht s s)
    rw [h.du_eq B]
    exact le_add_of_nonneg_right dist_nonneg
  have hh : S ≤ L * (1+D) * T ^ ε := by
    apply csSup_le (range_nonempty _)
    rintro _ ⟨⟨a,b⟩,rfl⟩
    exact hS hγ h2 ht a b
  exact (add_le_add ((le_add_of_nonneg_left zero_le_one).trans (ht s t))
    ((le_add_of_nonneg_left zero_le_one).trans (bound t s))).trans
      (H D S T hγ.nonneg h1 h2 hh le_rfl)

end OneSided.ProductCover.Continuation
