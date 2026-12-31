module

public import OneSided.SlidePrefix

/-!
# One-box extension of an intrinsic slide

Advance a prefix endpoint until its stable radius fits in a rectangle.
Form the local product with the next part of the center arc, then pull
it back. At the joining time and on the center line the value is fixed
by uniqueness of the bracket.
-/

@[expose] public section
open Function Metric Set
namespace OneSided

variable {M : Type} [MetricSpace M] {g : M ≃ₜ M}
  {A : PathAtlas g} {U : PathAtlas g.symm} {y p : M}

namespace LocalRectangle

variable (B : LocalRectangle A U)

/-- Both legs of the product and the diameter of a transported track
will be controlled at this single scale. -/
noncomputable def stepSize : ℝ := min (min B.r (B.ε/2)) (min (U.window/3) (1/3))

theorem step_pos : 0 < B.stepSize :=
  lt_min (lt_min B.r_pos (half_pos B.pos))
    (lt_min (div_pos U.window_pos (by norm_num)) (by norm_num))

theorem step_le : B.stepSize ≤ B.r := (min_le_left _ _).trans (min_le_left _ _)

theorem step_twice : 2 * B.stepSize ≤ B.ε := by
  have h : B.stepSize ≤ B.ε / 2 := (min_le_left _ _).trans (min_le_right _ _)
  linarith only [h]

theorem step_window : 3 * B.stepSize ≤ U.window := by
  have h : B.stepSize ≤ U.window / 3 := (min_le_right _ _).trans (min_le_left _ _)
  linarith only [h]

theorem step_one : 3 * B.stepSize ≤ 1 := by
  have h : B.stepSize ≤ 1 / 3 := (min_le_right _ _).trans (min_le_right _ _)
  linarith only [h]

noncomputable def move (m : ℕ) (x z : M) := g.symm^[m] (B.meet (g^[m] x) (g^[m] z))

theorem move_spec {m : ℕ} {x z : M} (h : dist (g^[m] x) (g^[m] z) ≤ B.ε) :
    Reach g A.θ (A.H^m * B.r) x (B.move m x z) ∧
    Reach g.symm U.θ B.r z (B.move m x z) := by
  obtain ⟨hs,hu⟩ := B.spec _ _ h
  have a := A.pull_reach m hs
  have b := U.push_le m hu
  have he := (show LeftInverse (⇑g.symm) (⇑g) from g.left_inv).iterate m
  rw [he] at a b
  exact ⟨a,b⟩

theorem move_source {m : ℕ} {x z : M}
    (h : Reach g A.θ B.stepSize (g^[m] x) (g^[m] z)) : B.move m x z = z := by
  have hn := h.lower.trans ((le_mul_of_one_le_left B.step_pos.le (by norm_num : (1:ℝ) ≤ 2)).trans
    B.step_twice)
  unfold move
  rw [B.eq_of_reach hn (h.mono A.nonneg B.step_le)
    ((Reach.refl _ _ _).mono U.nonneg B.r_pos.le)]
  exact (show LeftInverse (⇑g.symm) (⇑g) from g.left_inv).iterate m z

theorem move_center {m : ℕ} {x z : M}
    (h : Reach g.symm U.θ B.stepSize (g^[m] z) (g^[m] x)) : B.move m x z = x := by
  have hn := h.symm.lower.trans ((le_mul_of_one_le_left B.step_pos.le (by norm_num : (1:ℝ) ≤ 2)).trans
    B.step_twice)
  unfold move
  rw [B.eq_of_reach hn ((Reach.refl _ _ _).mono A.nonneg B.r_pos.le)
    (h.mono U.nonneg B.step_le)]
  exact (show LeftInverse (⇑g.symm) (⇑g) from g.left_inv).iterate m x

theorem move_continuous {X : Type*} [TopologicalSpace X] {s : Set X}
    {a b : X → M} (ha : ContinuousOn a s) (hb : ContinuousOn b s)
    {m : ℕ} (h : ∀ u ∈ s, dist (g^[m] (a u)) (g^[m] (b u)) ≤ B.ε) :
    ContinuousOn (fun u => B.move m (a u) (b u)) s := by
  have hf := g.continuous.iterate m
  exact (g.symm.continuous.iterate m).comp_continuousOn
    (B.continuous.comp ((hf.comp_continuousOn ha).prodMk (hf.comp_continuousOn hb)) h)

end LocalRectangle

variable [CompactSpace M]

namespace SlidePrefix

variable {r T S : ℝ} {c : CenterArc U y p} {h : SlideMap A y c.β}

/-- A new piece only has to satisfy the four boundary and reach estimates.
This gluing argument works for any construction of such a piece. -/
theorem glue (Q : SlidePrefix A U y c.β r T h) (hT : 0 ≤ T) (_hS : T ≤ S) (hr : 0 ≤ r)
    {F : ℝ → OrbitLeaf A y → M}
    (hc : ContinuousOn (fun q : ℝ × OrbitLeaf A y => F q.1 q.2)
      (Icc T S ×ˢ closedBall (OrbitLeaf.center A y) r))
    (join : ∀ z ∈ closedBall (OrbitLeaf.center A y) r, F T z = (h T z).pt)
    (center : ∀ t ∈ Icc T S, F t (OrbitLeaf.center A y) = c.β t)
    {a b : ℝ} (hb : 0 ≤ b)
    (leg : ∀ t ∈ Icc T S, ∀ z ∈ closedBall (OrbitLeaf.center A y) r,
      Reach g A.θ a (c.β t) (F t z) ∧ Reach g.symm U.θ b (h T z).pt (F t z)) :
    ∃ h' : SlideMap A y c.β, SlidePrefix A U y c.β r S h' ∧
      ∀ t ∈ Icc 0 T, ∀ z ∈ closedBall (OrbitLeaf.center A y) r, h' t z = h t z := by
  let D := closedBall (OrbitLeaf.center A y) r
  let h' : SlideMap A y c.β := fun t z =>
    if t ≤ T then h t z else onLeaf A (c.β t) (F t z)
  have old (t : ℝ) (ht : t ≤ T) (z : OrbitLeaf A y) : h' t z = h t z := ite_eq_left ht
  have new (t : ℝ) (ht : t ∈ Icc T S) (z : OrbitLeaf A y) (hz : z ∈ D) :
      (h' t z).pt = F t z := by
    rcases ht.1.eq_or_lt with e | he
    · subst t
      rw [old _ le_rfl, join _ hz]
    simp only [h', ite_eq_right (not_le.mpr he)]
    exact onLeaf_pt (A.asymptotic (leg t ht z hz).1)
  refine ⟨h', ⟨?_,?_,?_,?_,?_⟩, fun t ht z _ => old t ht.2 z⟩
  · intro z hz
    rw [old 0 hT, Q.origin z hz]
  · intro t ht
    rcases le_total t T with ho | hn
    · rw [old t ho, Q.center t ⟨ht.1,ho⟩]
    exact OrbitLeaf.ext ((new t ⟨hn,ht.2⟩ _ (mem_closedBall_self hr)).trans
      (center t ⟨hn,ht.2⟩))
  · let f (q : ℝ × OrbitLeaf A y) := (h' q.1 q.2).pt
    have h₁ : ContinuousOn f (Icc 0 T ×ˢ D) :=
      Q.continuous.congr fun q hq => congrArg OrbitLeaf.pt (old _ hq.1.2 _)
    have h₂ : ContinuousOn f (Icc T S ×ˢ D) := hc.congr fun q hq => new _ hq.1 _ hq.2
    apply (h₁.union_of_isClosed h₂ (isClosed_Icc.prod isClosed_closedBall)
      (isClosed_Icc.prod isClosed_closedBall)).mono
    intro q hq
    rcases le_total q.1 T with hq' | hq'
    · exact Or.inl ⟨⟨hq.1.1,hq'⟩,hq.2⟩
    · exact Or.inr ⟨⟨hq',hq.1.2⟩,hq.2⟩
  · obtain ⟨L,hL⟩ := Q.stable
    refine ⟨max L a, fun t ht z hz => ?_⟩
    rcases le_total t T with ho | hn
    · rw [old _ ho]
      exact (hL _ ⟨ht.1,ho⟩ _ hz).trans (le_max_left _ _)
    apply le_trans _ (le_max_right _ _)
    apply OrbitLeaf.dist_le
    rw [new t ⟨hn,ht.2⟩ z hz]
    exact (leg t ⟨hn,ht.2⟩ z hz).1.symm
  · obtain ⟨K,hK⟩ := Q.unstable
    refine ⟨K+b, fun t ht z hz => ?_⟩
    rcases le_total t T with ho | hn
    · rw [old _ ho]
      exact (hK _ ⟨ht.1,ho⟩ _ hz).mono U.nonneg (le_add_of_nonneg_right hb)
    rw [new t ⟨hn,ht.2⟩ z hz]
    have h₀ := hK T ⟨hT,le_rfl⟩ z hz
    exact h₀.join (leg t ⟨hn,ht.2⟩ z hz).2 U.nonneg h₀.nonneg hb

/-- A sufficiently contracted endpoint extends by one local product.
All times before the joining time keep their exact previous value. -/
theorem extend (Q : SlidePrefix A U y c.β r T h) (B : LocalRectangle A U)
    {θ H : ℝ} (hθ : A.θ ≤ θ) (hH : U.H ≤ H)
    (hr : 0 ≤ r) (hT : 0 ≤ T) (hS : T ≤ S) {m : ℕ}
    (hfit : ∀ z ∈ closedBall (OrbitLeaf.center A y) r,
      θ ^ m * dist (h T z) (OrbitLeaf.center A (c.β T)) ≤ B.stepSize)
    (hstep : (S-T) * H^m ≤ B.stepSize) :
    ∃ h' : SlideMap A y c.β, SlidePrefix A U y c.β r S h' ∧
      ∀ t ∈ Icc 0 T, ∀ z ∈ closedBall (OrbitLeaf.center A y) r, h' t z = h t z := by
  let F (t : ℝ) (z : OrbitLeaf A y) := B.move m (c.β t) (h T z).pt
  have h₁ (z : OrbitLeaf A y) (hz : z ∈ closedBall (OrbitLeaf.center A y) r) :
      Reach g A.θ B.stepSize (g^[m] (c.β T)) (g^[m] (h T z).pt) :=
    (A.push_reach m ((h T z).reach_dist (OrbitLeaf.center A (c.β T))).symm).mono A.nonneg
      ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ A.nonneg hθ _) dist_nonneg).trans (hfit z hz))
  have h₂ (t : ℝ) (ht : t ∈ Icc T S) :
      Reach g.symm U.θ B.stepSize (g^[m] (c.β T)) (g^[m] (c.β t)) :=
    c.forward hH ht.1 ((mul_le_mul_of_nonneg_right (sub_le_sub ht.2 (le_refl T))
      (pow_nonneg ((zero_le_one.trans U.H_ge).trans hH) m)).trans hstep)
  have hnear (t : ℝ) (ht : t ∈ Icc T S) (z : OrbitLeaf A y)
      (hz : z ∈ closedBall (OrbitLeaf.center A y) r) :
      dist (g^[m] (c.β t)) (g^[m] (h T z).pt) ≤ B.ε := by
    apply (dist_triangle _ (g^[m] (c.β T)) _).trans
    exact (add_le_add (h₂ t ht).symm.lower (h₁ z hz).lower).trans
      ((two_mul _).symm.trans_le B.step_twice)
  refine Q.glue hT hS hr (F := F) ?_ (fun z hz => B.move_source (h₁ z hz)) ?_
    B.r_pos.le (fun t ht z hz => B.move_spec (hnear t ht z hz))
  · refine B.move_continuous (s := Icc T S ×ˢ closedBall (OrbitLeaf.center A y) r) (m := m) (c.continuous.comp continuous_fst).continuousOn
      ((Q.at_time ⟨hT,le_rfl⟩).comp continuous_snd.continuousOn (fun _ hq => hq.2)) ?_
    exact fun q hq => hnear _ hq.1 _ hq.2
  · intro t ht
    unfold F
    rw [Q.center T ⟨hT,le_rfl⟩]
    exact B.move_center (h₂ t ht)

end SlidePrefix
end OneSided
