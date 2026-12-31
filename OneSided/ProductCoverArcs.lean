module

public import OneSided.ProductCoverSubdivision

/-!
# Uniform estimates on arbitrary lifted arcs

The path need only be continuous in the covering topology, with a
speed bound on its projection. Compactness controls stable distances
without assuming continuity of the intrinsic distance transverse to
a leaf. For the unstable estimate, contraction is applied before
selecting a short plaque, and the whole subarc is tested.
-/

@[expose] public section

open Function Filter Set Metric Topology
open scoped unitInterval
namespace OneSided.ProductCover

variable {M : Type} [MetricSpace M] [CompactSpace M] {g : M ≃ₜ M}
  {A : PathAtlas g} {U : PathAtlas g.symm} {x : M} {r : ℝ}

omit [CompactSpace M] in
theorem forward_bound (U : PathAtlas g.symm) (m : ℕ) (x y : M) :
    dist (g^[m] x) (g^[m] y) ≤ U.H^m * dist x y := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iterate_succ_apply',iterate_succ_apply',pow_succ',mul_assoc]
    exact (U.inverse _ _).trans (mul_le_mul_of_nonneg_left ih (zero_le_one.trans U.H_ge))

/-- In a small ambient tube, a continuous arc lifted to a single
unstable leaf is short on every subarc passing the tube test. -/
theorem unstable_arc {γ : I → OrbitLeaf U x} (hc : Continuous γ) {a b : I} {m : ℕ}
    (ht : ∀ t ∈ uIcc a b, dist (g^[m] (γ t).pt) (g^[m] (γ a).pt) ≤ U.window) :
    dist (γ a) (γ b) ≤ U.θ ^ m := by
  let f : I → M := fun t => g^[m] (γ t).pt
  have hf : Continuous f := (g.continuous.iterate m).comp (OrbitLeaf.continuous_pt.comp hc)
  obtain ⟨K,hK⟩ := isCompact_univ.bddAbove_image
    ((continuous_const (y := γ a)).dist hc).continuousOn
  have hb (t) (_ : t ∈ uIcc a b) : Reach g.symm U.θ (U.H^m * K) (f a) (f t) :=
    U.pull_reach m (((γ a).reach_dist (γ t)).mono U.nonneg (hK ⟨t,mem_univ _,rfl⟩))
  have h := U.push_reach m (U.short_of_preconnected isPreconnected_uIcc hf.continuousOn
    left_mem_uIcc ht hb b right_mem_uIcc)
  dsimp only [f] at h
  have e := (show LeftInverse (⇑g.symm) (⇑g) from g.left_inv).iterate m
  rw [e,e,mul_one] at h
  exact OrbitLeaf.dist_le _ _ h

namespace Continuation

variable (h : Continuation A U)

/-- The speed of the base path is measured in M. -/
structure Arc (h : Continuation A U) (γ : I → Plane A U x) (D : ℝ) : Prop where
  continuous : Continuous γ
  nonneg : 0 ≤ D
  speed : ∀ a b, dist (h.project x (γ a)) (h.project x (γ b)) ≤ D * dist a b

/-- A uniform bound for the horizontal projections of a single compact
arc. No speed estimate is needed here. -/
theorem stable_range (B R : LocalRectangle A U) (hd : R.r ≤ B.stepSize)
    {γ : I → Plane A U x} (hc : Continuous γ) :
    BddAbove (range (fun p : I × I => 1 + h.ds (γ p.1) (γ p.2))) := by
  let P : I × I → M := fun p => h.project x (bracket (γ p.1) (γ p.2))
  have hp : Continuous P := (h.continuous_project B x).comp ((continuous_bracket x).comp
    ((hc.comp continuous_fst).prodMk (hc.comp continuous_snd)))
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hp) R.ε R.pos
  refine ⟨1 + (1 + 1 / (δ/2)) * R.r,?_⟩
  rintro _ ⟨⟨s,t⟩,rfl⟩
  apply add_le_add le_rfl
  apply subdivide zero_le_one (half_pos hδ) R.r_pos.le
    (fun u => h.horizontal (γ s).2 (γ u).1) _ s t
  intro a b hab
  rw [one_mul] at hab
  let η := fun u => bracket (γ u) (γ s)
  have hη : Continuous η := hc.fst.prodMk continuous_const
  apply (h.local_legs B R hd hη (a := a) (b := b) ?_).1
  intro u hu'
  apply hu (a := (u,s)) (b := (a,s))
  rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg]
  exact (subarc hu').trans_lt (hab.trans_lt (half_lt_self hδ))

variable {h} {γ : I → Plane A U x} {D S ξ : ℝ}

/-- At the contraction time of the tube, each projected subarc with
short expanded base chord belongs to one unstable plaque. -/
theorem Arc.step (H : h.Arc γ D) (B : LocalRectangle A U)
    (hξ : 3 * ξ ≤ U.window) (hS : ∀ s t, 1 + h.ds (γ s) (γ t) ≤ S)
    {m : ℕ} (hm : A.θ ^ m * S ≤ ξ) {a b : I} (hab : U.H^m * D * dist a b ≤ ξ)
    (s : I) :
    dist (h.upright B (γ s).1 (γ a).2) (h.upright B (γ s).1 (γ b).2) ≤ U.θ^m := by
  let v := fun t => h.upright B (γ s).1 (γ t).2
  let p := h.project x ∘ γ
  have tube (t) : dist (g^[m] (p t)) (g^[m] (v t).pt) ≤ ξ := by
    have hreach := (h.horizontal (γ t).2 (γ t).1).reach_dist (h.horizontal (γ t).2 (γ s).1)
    exact (hreach.estimate m).trans ((mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_left zero_le_one).trans (hS t s)) (pow_nonneg A.nonneg _)).trans hm)
  have hH := pow_nonneg (zero_le_one.trans U.H_ge) m
  apply unstable_arc ((h.upright B (γ s).1).continuous.comp H.continuous.snd) (m := m)
  intro t ht
  have near : dist (g^[m] (p t)) (g^[m] (p a)) ≤ ξ := by
    apply (forward_bound U m _ _).trans
    apply (mul_le_mul_of_nonneg_left (H.speed t a) hH).trans
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left (subarc ht) (mul_nonneg hH H.nonneg)).trans hab
  exact (dist_triangle _ (g^[m] (p t)) _).trans ((add_le_add
    ((dist_comm _ _).trans_le (tube t))
    ((dist_triangle _ (g^[m] (p a)) _).trans (add_le_add near (tube a)))).trans
      (by linarith only [hξ]))

variable (h)

theorem unstable_projection (B : LocalRectangle A U) :
    ∃ C p : ℝ, 0 < C ∧ 0 < p ∧ ∀ {x : M} {γ : I → Plane A U x} {D S : ℝ},
      h.Arc γ D → 1 ≤ S → (∀ s t, 1 + h.ds (γ s) (γ t) ≤ S) →
        ∀ s t, 1 + h.du (γ s) (γ t) ≤ C * (1 + D) * S ^ p := by
  let ξ := min 1 (U.window/3)
  have hξ : 0 < ξ := lt_min zero_lt_one (div_pos U.window_pos (by norm_num))
  have hθ : 0 < A.θ := by
    by_contra! he
    exact (not_lt_of_ge A.product) ((mul_nonpos_of_nonneg_of_nonpos
      (zero_le_one.trans A.H_ge) he).trans_lt zero_lt_one)
  obtain ⟨K,p,hK,hp,htime⟩ := contraction_time hθ A.lt U.H_ge hξ (min_le_left _ _)
  refine ⟨2 + K / ξ,p,by positivity,hp,?_⟩
  intro x γ D S H hS hS' s t
  obtain ⟨m,hm,hH⟩ := htime S hS
  have hx : 3 * ξ ≤ U.window := by
    have ht : ξ ≤ U.window/3 := min_le_right _ _
    linarith only [ht]
  have hD := H.nonneg
  have hU := zero_lt_one.trans_le U.H_ge
  have hf := subdivide (mul_nonneg (pow_nonneg hU.le m) hD) hξ zero_le_one
    (fun a => h.upright B (γ s).1 (γ a).2)
    (fun _ _ hab => (H.step B hx hS' hm hab s).trans (pow_le_one₀ U.nonneg U.lt.le)) s t
  have hbase := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hD)
    (Real.one_le_rpow hS hp.le)
  calc
    _ ≤ 1 + (1 + U.H ^ m * D / ξ) * 1 := add_le_add le_rfl hf
    _ ≤ 2 * ((1+D) * S^p) + K * S^p * (1+D) / ξ := by
      rw [mul_one,← add_assoc,one_add_one_eq_two]
      exact add_le_add (le_mul_of_one_le_right (by norm_num) hbase)
        (div_le_div_of_nonneg_right (mul_le_mul hH (le_add_of_nonneg_left zero_le_one)
          hD (by positivity)) hξ.le)
    _ = _ := by ring

end Continuation
end OneSided.ProductCover
