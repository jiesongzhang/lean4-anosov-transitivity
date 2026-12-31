module

public import OneSided.FiberCounting
public import Mathlib.Topology.Covering.Deck

/-!
# Lifted paths with an additive speed budget

The domain carries only its topology. Reparametrization is done on the
domain of the covering and the estimates are checked on its image.
No global Lipschitz constant for any deck transformation is used.
-/

@[expose] public section
open Function Set Metric unitInterval
namespace OneSided.ProductCover.LiftBall
variable {E : Type*} {M : Type} [TopologicalSpace E] [MetricSpace M] {p : E → M}
  {x y z : E} {a b : ℝ}

theorem refl (p : E → M) (x : E) {a : ℝ} (ha : 0 ≤ a) : x ∈ LiftBall p x a :=
  ⟨fun _ => x,continuous_const,rfl,rfl,fun _ _ => (dist_self _).trans_le (by positivity)⟩

theorem mono (h : y ∈ LiftBall p x a) (hab : a ≤ b) : y ∈ LiftBall p x b := by
  obtain ⟨γ,hc,h0,h1,hs⟩ := h
  exact ⟨γ,hc,h0,h1,fun s t => (hs s t).trans (mul_le_mul_of_nonneg_right hab dist_nonneg)⟩

theorem translate (u : deck p) (h : y ∈ LiftBall p x a) :
    u • y ∈ LiftBall p (u • x) a := by
  obtain ⟨γ,hc,h0,h1,hs⟩ := h
  refine ⟨fun t => u • γ t,hc.const_smul u,congrArg (u • ·) h0,congrArg (u • ·) h1,?_⟩
  intro s t
  rw [deck.proj_smul u,deck.proj_smul u]
  exact hs s t

theorem symm (h : y ∈ LiftBall p x a) : x ∈ LiftBall p y a := by
  obtain ⟨γ,hc,h0,h1,hs⟩ := h
  refine ⟨fun t => γ (σ t),hc.comp continuous_symm,by simpa,by simpa,?_⟩
  intro s t
  have he : dist (σ s) (σ t) = dist s t := by
    rw [Subtype.dist_eq,Subtype.dist_eq,Real.dist_eq,Real.dist_eq,
      coe_symm_eq,coe_symm_eq,sub_sub_sub_cancel_left,abs_sub_comm]
  exact (hs (σ s) (σ t)).trans_eq (by rw [he])

omit [TopologicalSpace E] in
private theorem ordered_speed {c : I → E}
    (h : ∀ s t, dist (p (c s)) (p (c t)) ≤ a * dist s t)
    (ha : 0 < a) (s t : I) (hst : a * (s : ℝ) ≤ a * (t : ℝ)) :
    dist (p (c s)) (p (c t)) ≤ a * (t : ℝ) - a * (s : ℝ) := by
  apply (h s t).trans_eq
  rw [Subtype.dist_eq,Real.dist_eq,abs_sub_comm,abs_of_nonneg
    (sub_nonneg.mpr ((mul_le_mul_iff_right₀ ha).mp hst)),mul_sub]

theorem join (h : y ∈ LiftBall p x a) (k : z ∈ LiftBall p y b)
    (ha : 0 < a) (hb : 0 < b) : z ∈ LiftBall p x (a+b) := by
  obtain ⟨c,hc,hc0,hc1,hcs⟩ := h
  obtain ⟨d,hd,hd0,hd1,hds⟩ := k
  let C : Path x y := ⟨⟨c,hc⟩,hc0,hc1⟩
  let D : Path y z := ⟨⟨d,hd⟩,hd0,hd1⟩
  let T (s : I) : ℝ := (a+b) * s
  have hT : Monotone T := fun _ _ h => mul_le_mul_of_nonneg_left h (by positivity)
  have h0 : T 0 = 0 := by simp [T]
  have h1 : T 1 = a + b := by simp [T]
  let l (s : I) (hs : T s ≤ a) : I :=
    ⟨T s / a, div_nonneg (h0 ▸ hT (show (0 : I) ≤ s from s.2.1)) ha.le,
      (div_le_one ha).mpr hs⟩
  let r (s : I) (hs : a < T s) : I :=
    ⟨(T s - a) / b, div_nonneg (sub_nonneg.mpr hs.le) hb.le,
      (div_le_one hb).mpr (by
        have := hT (show s ≤ (1 : I) from s.2.2)
        linarith only [this, h1])⟩
  have hl (s : I) (hs : T s ≤ a) : a * ↑(l s hs) = T s := mul_div_cancel₀ _ ha.ne'
  have hr (s : I) (hs : a < T s) : b * ↑(r s hs) = T s - a := mul_div_cancel₀ _ hb.ne'
  let f (s : I) := if T s ≤ a then C.extend (T s / a) else D.extend ((T s - a) / b)
  have hf : Continuous f := by
    have ht : Continuous T := continuous_const.mul continuous_subtype_val
    refine continuous_if_le ht continuous_const
      (C.continuous_extend.comp (ht.div_const a)).continuousOn
      (D.continuous_extend.comp ((ht.sub continuous_const).div_const b)).continuousOn ?_
    intro s hs
    rw [hs,div_self ha.ne',sub_self,zero_div,C.extend_one,D.extend_zero]
  have hleft (s : I) (hs : T s ≤ a) : f s = c (l s hs) := by
    simp only [f,ite_eq_left hs]
    exact C.extend_apply (l s hs).property
  have hright (s : I) (hs : ¬ T s ≤ a) : f s = d (r s (lt_of_not_ge hs)) := by
    simp only [f,ite_eq_right hs]
    exact D.extend_apply (r s (lt_of_not_ge hs)).property
  have speed (s t : I) (hst : s ≤ t) :
      dist (p (f s)) (p (f t)) ≤ (a+b) * dist s t := by
    rw [Subtype.dist_eq,Real.dist_eq,abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (show (s : ℝ) ≤ t from hst)),mul_sub]
    change _ ≤ T t - T s
    have hst' := hT hst
    by_cases ht : T t ≤ a
    · have hs := hst'.trans ht
      rw [hleft s hs,hleft t ht]
      apply (ordered_speed hcs ha (l s hs) (l t ht) (by
        rw [hl s hs,hl t ht]
        exact hst')).trans_eq
      rw [hl s hs,hl t ht]
    · have ht' := lt_of_not_ge ht
      by_cases hs : T s ≤ a
      · rw [hleft s hs,hright t ht]
        have left := ordered_speed hcs ha (l s hs) 1 (by
          simpa only [hl s hs,show ((1 : I) : ℝ) = 1 by rfl,mul_one])
        have right := ordered_speed hds hb 0 (r t ht') (by
          rw [hr t ht',show ((0 : I) : ℝ) = 0 by rfl,mul_zero]
          exact sub_nonneg.mpr ht'.le)
        rw [hl s hs,show ((1 : I) : ℝ) = 1 by rfl,mul_one,hc1] at left
        rw [hr t ht',show ((0 : I) : ℝ) = 0 by rfl,mul_zero,hd0] at right
        exact (dist_triangle _ _ _).trans ((add_le_add left right).trans_eq (by ring))
      · rw [hright s hs,hright t ht]
        apply (ordered_speed hds hb (r s (lt_of_not_ge hs)) (r t ht') (by
          rw [hr s (lt_of_not_ge hs),hr t ht']
          exact sub_le_sub_right hst' a)).trans_eq
        rw [hr s (lt_of_not_ge hs),hr t ht',sub_sub_sub_cancel_right]
  refine ⟨f,hf,?_,?_,?_⟩
  · have hs : T 0 ≤ a := h0.trans_le ha.le
    rw [hleft _ hs,show l 0 hs = 0 from Subtype.ext (by simp [l,h0]),hc0]
  · have hs : ¬ T 1 ≤ a := by linarith only [h1,hb]
    rw [hright _ hs,show r 1 (lt_of_not_ge hs) = 1 from Subtype.ext
      (by simp [r,h1,hb.ne']),hd1]
  · intro s t
    rcases le_total s t with hst | hts
    · exact speed s t hst
    · rw [dist_comm,dist_comm s t]
      exact speed t s hts

end OneSided.ProductCover.LiftBall
