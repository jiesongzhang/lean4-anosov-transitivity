module

public import OneSided.CutoffPartition
public import OneSided.HolonomyDisks
public import OneSided.ProductCoverTransport
public import OneSided.PolynomialProduct

/-!
# Radial estimates without a basin boundary

Use the actual disk map at time zero. No rescaling time k is needed.
The endpoint of a short remaining arc is handled by a single terminal
box, including j = 0. The dyadic subdivision uses the radius
c t / D(j)^2 within the disk margin.
-/

@[expose] public section

open Function Filter Set Metric Topology
open OneSided.LiftedProduct
namespace OneSided.ProductCover

variable {M : Type} [MetricSpace M] [CompactSpace M] {g : M ≃ₜ M}
  {A : PathAtlas g} {U : PathAtlas g.symm} {y v p : M}
  {d : ℕ} {D : ℕ → ℝ} {G : CoverCharts d D}

noncomputable def patch (F : OrbitLeaf A y → OrbitLeaf A v) (x : OrbitLeaf A y) (u : ℝ) :
    Patch where
  Y := OrbitLeaf A v
  core := F '' closedBall x (u/2)
  full := F '' closedBall x u

/-- These are individual local disk tests. They do not quantify over
any path, prefix, or cover. -/
structure Tests (A : PathAtlas g) (U : PathAtlas g.symm) {d : ℕ} {D : ℕ → ℝ}
    (G : CoverCharts d D) where
  rect : LocalRectangle A U
  r : ℝ
  pos : 0 < r
  unit : r ≤ 1
  window : r ≤ A.window/2
  ε : ℝ
  small : 0 < ε
  boxes : 1 + 1 / rect.stepSize ≤ G.A
  growth : U.H ≤ G.H
  expand : A.H ≤ G.H
  tail : G.tail ≤ A.window/2
  check : ∀ {y v : M} {j : ℕ} {F : OrbitLeaf A y → OrbitLeaf A v}, 0 < j →
    DiskMap A U r j ε F → ∀ x ∈ closedBall (OrbitLeaf.center A y) r,
    ∀ u : ℝ, 0 < u → u ≤ r → closedBall x u ⊆ closedBall (OrbitLeaf.center A y) r →
    ¬ (patch F x u).covers G.ρ ∧
      EnergyData d G.A (G.A * D j ^ 2) (2 + G.A * G.H ^ (2 * j) / u)
        G.ρ (patch F x u).core (patch F x u).full

namespace Tests

variable (P : Tests A U G) {c : CenterArc U y p} {T : ℝ} {h : SlideMap A y c.β}

noncomputable def η : ℝ := min (min U.γ U.δ) (min (P.ε/U.C) (A.window/4))

theorem eta_pos : 0 < P.η :=
  lt_min (lt_min U.radius_pos U.small_pos)
    (lt_min (div_pos P.small U.C_pos) (div_pos A.window_pos (by norm_num)))

theorem eta_le : 2 * P.η + A.window/2 ≤ A.window := by
  have h : P.η ≤ A.window/4 := (min_le_right _ _).trans (min_le_right _ _)
  linarith only [h]

include P in
theorem one_le : 1 ≤ G.A :=
  (le_add_of_nonneg_right (one_div_pos.mpr P.rect.step_pos).le).trans P.boxes

def Short (P : Tests A U G) (T : ℝ) (h : SlideMap A y c.β) (j : ℕ) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ z ∈ closedBall (OrbitLeaf.center A y) P.r,
    dist (g.symm^[j] z.pt) (g.symm^[j] (h t z).pt) < P.η

theorem disk (Q : SlidePrefix A U y c.β P.r T h) {j : ℕ} (hs : P.Short T h j)
    {t : ℝ} (ht : t ∈ Icc 0 T) : DiskMap A U P.r j P.ε (h t) := by
  have h₁ : P.η ≤ min U.γ U.δ := min_le_left _ _
  have h₂ : P.η ≤ P.ε / U.C := (min_le_right _ _).trans (min_le_left _ _)
  exact Q.diskMap (h₁.trans (min_le_left _ _)) (h₁.trans (min_le_right _ _))
    ((mul_comm _ _).trans_le ((le_div_iff₀ U.C_pos).mp h₂)) hs ht

theorem profile (Q : SlidePrefix A U y c.β P.r T h) {j : ℕ} (hs : P.Short T h j)
    {t : ℝ} (ht : t ∈ Icc 0 T) {z : OrbitLeaf A y}
    (hz : z ∈ closedBall (OrbitLeaf.center A y) P.r) :
    ∃ a, G.Profile j a ∧ dist (h t z) (OrbitLeaf.center A (c.β t)) ≤ a 1 := by
  let o := OrbitLeaf.center A y
  let F := h t
  obtain ⟨γ,hγ⟩ := (OrbitLeaf.segments A y).radial o z
  let a (s : ℝ) := dist (F z) (F (γ s))
  have hR : dist z o ≤ P.r := mem_closedBall.mp hz
  have terminal (u : ℝ) (hu : 0 ≤ u) (hfit : G.H^j * u ≤ A.window/2) : a u ≤ G.A := by
    have step : ∀ w ∈ γ '' Icc 0 u, dist (F w) (F (γ 0)) ≤ 1 := by
      refine Q.terminal_box ht P.eta_le (hs _ ht) ?_
        (isPreconnected_Icc.image _ hγ.lip.continuous.continuousOn)
        (mem_image_of_mem _ (left_mem_Icc.mpr hu)) ?_
      · rintro _ ⟨s,hs',rfl⟩
        exact hγ.mem hz hs'.1
      rintro _ ⟨s,hs',rfl⟩
      apply mem_closedBall.mpr
      have hb : dist (γ s) (γ 0) ≤ u := by
        simpa only [sub_zero] using (hγ.step hs'.1).trans (sub_le_sub_right hs'.2 0)
      have he := A.inverse_iterate_bound
        (A.asymptotic ((γ 0).reach_dist (γ s))) j
      have hh : dist (OrbitLeaf.back A y j (γ 0)) (OrbitLeaf.back A y j (γ s)) ≤
          A.H^j * dist (γ 0) (γ s) := by
        rw [← A.leafDist_eq,OrbitLeaf.back_pt,OrbitLeaf.back_pt]
        exact he.2
      rw [dist_comm]
      exact hh.trans ((mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans A.H_ge) P.expand _)
        ((dist_comm _ _).le.trans hb) dist_nonneg
          (pow_nonneg (zero_le_one.trans G.H_ge) _)).trans hfit)
    have hstep := step _ (mem_image_of_mem _ (right_mem_Icc.mpr hu))
    rw [hγ.start,dist_comm] at hstep
    exact hstep.trans P.one_le
  refine ⟨a,⟨?_,?_⟩,?_⟩
  · intro u hu hfit
    exact terminal u hu.le ((mul_comm _ _).le.trans
      (((le_div_iff₀ (pow_pos (zero_lt_one.trans_le G.H_ge) j)).mp hfit).trans P.tail))
  · intro u w hu huw _ hstep
    by_cases hzu : u ≤ dist z o
    · have hD := one_le_pow₀ (G.lower j) (n := 2)
      let b := G.c * u / D j ^ 2
      have hb : 0 < b := div_pos (mul_pos G.c_pos hu) (zero_lt_one.trans_le hD)
      have hb' : b ≤ u := (div_le_self (mul_pos G.c_pos hu).le hD).trans
        (mul_le_of_le_one_left hu.le (G.c_le.trans (by norm_num)))
      have hsub : closedBall (γ u) b ⊆ closedBall o P.r := by
        intro v hv
        have he := hγ.radius u hu.le
        rw [max_eq_left (sub_nonneg.mpr hzu)] at he
        exact mem_closedBall.mpr ((dist_triangle _ (γ u) _).trans
          (by linarith only [mem_closedBall.mp hv,he,hb',hR]))
      have hw : dist (γ w) (γ u) ≤ b/2 := (hγ.step huw).trans
        (by change 2 * (w - u) ≤ b at hstep; linarith only [hstep])
      have hdiff : a w - a u ≤ dist (F (γ w)) (F (γ u)) := by
        unfold a
        rw [sub_le_iff_le_add',dist_comm (F (γ w))]
        exact dist_triangle _ _ _
      by_cases hj : j = 0
      · subst j
        have hs' := Q.terminal_box ht P.eta_le (hs _ ht) hsub
          ((OrbitLeaf.segments A y).preconnected _ _) (mem_closedBall_self hb.le)
          (by
            intro v hv
            rw [OrbitLeaf.back_zero,OrbitLeaf.back_zero]
            exact closedBall_subset_closedBall (hb'.trans (hzu.trans (hR.trans P.window))) hv)
        exact Or.inl (hdiff.trans ((hs' _ (mem_closedBall.mpr
          (hw.trans (half_le_self hb.le)))).trans P.one_le))
      obtain ⟨hole,energy⟩ := P.check (Nat.pos_of_ne_zero hj) (P.disk Q hs ht) _
        (hγ.mem hz hu.le) b hb (hb'.trans (hzu.trans hR)) hsub
      exact Or.inr ⟨patch F (γ u) b,hole,energy,F (γ w),mem_image_of_mem _ (mem_closedBall.mpr hw),
        F (γ u),mem_image_of_mem _ (mem_closedBall_self (half_pos hb).le),hdiff⟩
    · have hlo := (not_le.mp hzu).le
      left
      unfold a
      rw [hγ.stop (hlo.trans huw),hγ.stop hlo,sub_self]
      exact G.A_pos.le
  · unfold a F
    rw [hγ.stop (hR.trans P.unit),Q.center t ht]

end Tests
end OneSided.ProductCover
