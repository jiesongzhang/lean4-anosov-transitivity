module

public import OneSided.ProductCoverDynamics
public import OneSided.BlockPowers

/-!
# Actual stable and unstable classes for the lifted original map

A lift is uniformly continuous in the lifted metric by a small-rectangle
argument on each short segment. In particular the adapted time and the
original time define the same asymptotic relation upstairs. Thus the
two classes recognized from bounded half-orbits are exactly the forward
and backward asymptotic classes.
-/

@[expose] public section

open Function Filter Set Metric Topology
open scoped unitInterval
namespace OneSided.ProductCover

/-- Passing to multiples does not change convergence for a uniformly
continuous map, even on a noncompact space. -/
theorem uniform_asymptotic_power {X : Type*} [MetricSpace X] {F : X → X}
    (hf : UniformContinuous F) {N : ℕ} (hN : 0 < N) (x y : X) :
    Asymptotic (F^[N]) x y ↔ Asymptotic F x y := by
  constructor
  · intro h
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let block (z : X) (i : Fin N) := F^[i.val] z
    have hc : UniformContinuous block := uniformContinuous_pi.mpr fun i => UniformContinuous.iterate F i.val hf
    obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuous_iff.mp hc ε hε
    obtain ⟨k,hk⟩ := eventually_atTop.mp (h.eventually_lt_const hδ)
    filter_upwards [eventually_ge_atTop (k*N)] with n hn
    have b := (dist_pi_lt_iff hε).mp (hu (hk (n/N) ((Nat.le_div_iff_mul_le hN).mpr hn)))
      ⟨n % N,Nat.mod_lt n hN⟩
    rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,← Nat.mod_add_div n N,
      iterate_add_apply,iterate_add_apply,iterate_mul]
    exact b
  · intro h
    have ht : Tendsto (fun n => N*n) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hN) tendsto_id
    exact (h.comp ht).congr' (Eventually.of_forall fun n => by simp only [comp_apply,iterate_mul])

theorem asymptotic_bounded {X : Type*} [MetricSpace X] {F : X → X} {x y : X}
    (h : Asymptotic F x y) : ∃ C : ℝ, ∀ n : ℕ, dist (F^[n] x) (F^[n] y) ≤ C := by
  obtain ⟨C,hC⟩ := h.bddAbove_range
  exact ⟨C,fun n => hC (mem_range_self n)⟩

namespace Total

variable {M : Type} [MetricSpace M] [CompactSpace M] {g f : M ≃ₜ M}
  {A : PathAtlas g} {U : PathAtlas g.symm} {h : Continuation A U}
  {hs : Dynamics.HasTwoSidedShadowing g} {x : M} {r : ℝ}
  {F : Total h hs x ≃ₜ Total h hs x}

theorem lift_uniform (hr : 0 < r) (Q : Quantitative A U r) (hf : Semiconj proj F f) :
    UniformContinuous F := by
  apply Metric.uniformContinuous_iff.mpr
  intro ε hε
  obtain ⟨B,-⟩ := LocalRectangle.exists_small A U hs zero_lt_one
  obtain ⟨D,hD⟩ := LocalRectangle.exists_small A U hs (lt_min B.step_pos (half_pos hε))
  have hd := hD.le.trans (min_le_left _ _)
  have hd' := hD.trans_le (min_le_right _ _)
  obtain ⟨δ,hδ,hsmall⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) D.ε D.pos
  refine ⟨δ,hδ,?_⟩
  intro e w he
  obtain ⟨γ,hγ,h₀,h₁,hstep⟩ := segments h hs hr Q x e w
  have speed (s t : I) : dist (γ s) (γ t) < δ := by
    have step (a b : I) (hab : a ≤ b) : dist (γ a) (γ b) < δ :=
      (hstep a b hab).trans_lt ((mul_le_of_le_one_right dist_nonneg
        ((sub_le_self _ a.2.1).trans b.2.2)).trans_lt he)
    rcases le_total s t with hst | hst
    · exact step _ _ hst
    rw [dist_comm]
    exact step _ _ hst
  let η := (coords h hs x) ∘ F ∘ γ
  have near (s t : I) : h.ds (η s) (η t) ≤ D.r ∧ h.du (η s) (η t) ≤ D.r := by
    apply h.local_legs B D hd ((coords h hs x).continuous.comp (F.continuous.comp hγ))
    intro u _
    change dist (F (γ u)).proj (F (γ s)).proj < _
    rw [hf,hf]
    exact hsmall (((γ u).projected _).trans_lt (speed _ _))
  rw [← h₀,← h₁]
  exact (h.bracket_cost B (η 0) (η 1)).upper.trans_lt
    ((add_le_add (near 0 1).2 (near 1 0).1).trans_lt
      ((add_lt_add hd' hd').trans_eq (add_halves _)))

variable [PreconnectedSpace M] {N : ℕ}

theorem stable_iff (hr : 0 < r) (Q : Quantitative A U r)
    (hN : 0 < N) (hg : power f N = g) (hf : Semiconj proj F f) (e w : Total h hs x) :
    Asymptotic F w e ↔ w ∈ e.stable := by
  have hG : Semiconj proj (power F N) g := hg ▸ hf.iterate_right N
  let G := power F N
  rw [← uniform_asymptotic_power (lift_uniform hr Q hf) hN]
  constructor
  · exact fun ha => (bounded_forward hr Q hG w e).mp (asymptotic_bounded ha)
  intro hw
  have eq (n : ℕ) : (G^[n] e).meet (G^[n] w) = G^[n] e := by
    induction n with
    | zero => exact congrArg mk (Prod.ext rfl (show w.plane.2 = e.plane.2 from hw))
    | succ n ih => rw [iterate_succ_apply',iterate_succ_apply',← map_meet hG,ih]
  have ht : Tendsto (fun n : ℕ => A.θ^n * w.ds e) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one A.nonneg A.lt).mul_const (w.ds e)
  apply squeeze_zero (fun _ => dist_nonneg) _ ht
  intro n
  have hh := (G^[n] w).stable_dist_le (G^[n] e)
  rw [eq] at hh
  exact hh.trans (contracts hG n w e).1

theorem unstable_iff (hr : 0 < r) (Q : Quantitative A U r)
    (hN : 0 < N) (hg : power f N = g) (hf : Semiconj proj F f) (e w : Total h hs x) :
    Asymptotic F.symm w e ↔ w ∈ e.unstable := by
  have hG : Semiconj proj (power F N) g := hg ▸ hf.iterate_right N
  let G := power F N
  rw [← uniform_asymptotic_power (lift_uniform hr Q (inverse_semiconj hf)) hN]
  constructor
  · exact fun ha => (bounded_backward hr Q hG w e).mp (asymptotic_bounded ha)
  intro hw
  have eq (n : ℕ) : (G.symm^[n] w).meet (G.symm^[n] e) = G.symm^[n] e := by
    induction n with
    | zero => exact congrArg mk (Prod.ext (show w.plane.1 = e.plane.1 from hw) rfl)
    | succ n ih =>
      rw [iterate_succ_apply',iterate_succ_apply']
      apply G.injective
      rw [map_meet hG,G.apply_symm_apply,G.apply_symm_apply,ih]
  have ht : Tendsto (fun n : ℕ => U.θ^n * w.du e) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one U.nonneg U.lt).mul_const (w.du e)
  apply squeeze_zero (fun _ => dist_nonneg) _ ht
  intro n
  have hh := (G.symm^[n] w).unstable_dist_le (G.symm^[n] e)
  rw [eq] at hh
  exact hh.trans (contracts hG n w e).2

end Total
end OneSided.ProductCover
