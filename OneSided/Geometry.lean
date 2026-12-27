module

public import OneSided.Radial
public import OneSided.Lifting
public import OneSided.Patch

/-!
# From local disk geometry to the rescaling alternatives

The complementary set A lives on the original leaf. The same set is carried
by each inverse iterate. At the terminal time we only use a product box on a
connected set, so closeness of two endpoints in different sheets cannot
accidentally be used as a bound on the transported chord.
-/

@[expose] public section

namespace OneSided.Charts

open Set Metric

variable {d : ℕ} {D : ℕ → ℝ} {G : Charts d D} {S Y : Type}
  [MetricSpace S] [MetricSpace Y]

/-- Local data for a disk of radius r on a prefix with short j-th pullbacks.
The k-th pulled-back leaf may have a different model metric from the source.
The final product box and the intermediate patches are needed only on sets
that fit at the indicated scale. -/
structure Distortion.DiskData (B : G.Distortion) (j : ℕ) (F : S → Y)
    (o : S) (r : ℝ) (A : Set S) where
  Z : ℕ → Type
  [metric : ∀ k, MetricSpace (Z k)]
  [proper : ∀ k, ProperSpace (Z k)]
  paths : ∀ k, HasSegments (Z k)
  back : ∀ k, S ≃ₜ Z k
  initial : Isometry (back 0)
  expand : ∀ k < j, ∀ x y, dist (back (k+1) x) (back (k+1) y) ≤
    G.H * dist (back k x) (back k y)
  scale : ℝ
  tail_le : G.tail ≤ scale
  delta_le : ∀ n, Real.exp (B.L / (1 - B.q)) * G.δ n ≤ scale
  box : ∀ U ⊆ closedBall o r, IsPreconnected U → ∀ x ∈ U,
    MapsTo (back j) U (closedBall (back j x) scale) → ∀ w ∈ U, dist (F w) (F x) ≤ G.A
  lift : ∀ k ≤ j, ∀ x ∈ closedBall o r,
    infDist (back k x) (back k '' A) ≤ G.H * G.ρ₀ →
      Nonempty (B.LiftData j k (back k) x)
  patch : ∀ k < j, ∀ x ∈ closedBall o r,
    G.ρ₀ ≤ infDist (back k x) (back k '' A) → ∀ (n : ℕ) (u : ℝ), 0 < u →
    closedBall x u ⊆ closedBall o r →
    MapsTo (back k) (closedBall x u)
      (closedBall (back k x) (Real.exp (B.L / (1 - B.q)) * G.δ n)) →
    Nonempty (G.PatchData n j k F x u)

attribute [instance] Distortion.DiskData.metric Distortion.DiskData.proper

namespace Distortion.DiskData

variable {B : G.Distortion} {j : ℕ} {F : S → Y} {o z : S} {r R : ℝ} {A : Set S}
    (P : B.DiskData j F o r A)

noncomputable def gap (x : S) (k : ℕ) : ℝ :=
  infDist (P.back k x) (P.back k '' A)

theorem initial_gap (hne : A.Nonempty) (x : S) : P.gap x 0 ≤ infDist x A := by
  simpa only [gap, one_mul] using gap_map (f := P.back 0) (B := P.back 0 '' A)
    hne (mapsTo_image _ _) zero_le_one
    (fun a b => by rw [one_mul, P.initial.dist_eq]) x

theorem gap_step (hne : A.Nonempty) (x : S) (k : ℕ) (hk : k < j) :
    P.gap x (k+1) ≤ G.H * P.gap x k := by
  let f := fun w => P.back (k+1) ((P.back k).symm w)
  have hm : MapsTo f (P.back k '' A) (P.back (k+1) '' A) := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, ha, by simp [f]⟩
  have hl : ∀ u v, dist (f u) (f v) ≤ G.H * dist u v := by
    intro u v
    simpa only [Homeomorph.apply_symm_apply] using
      P.expand k hk ((P.back k).symm u) ((P.back k).symm v)
  simpa only [f, gap, Homeomorph.symm_apply_apply] using
    gap_map (hne.image _) hm (zero_le_one.trans G.H_ge) hl (P.back k x)

theorem back_le (x y : S) (k : ℕ) (hk : k ≤ j) :
    dist (P.back k x) (P.back k y) ≤ G.H ^ k * dist x y := by
  induction k with
  | zero => rw [pow_zero, one_mul, P.initial.dist_eq]
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    exact (P.expand k hk x y).trans
      (mul_le_mul_of_nonneg_left (ih (by omega)) (zero_le_one.trans G.H_ge))

variable {γ : ℝ → S} (hγ : Radial o z γ) (hz : z ∈ closedBall o r)

include P hγ hz

/-- Use the whole intervening arc in the terminal box. -/
theorem chord {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s)
    (hfit : ∀ u ∈ Icc t s, dist (P.back j (γ u)) (P.back j (γ t)) ≤ P.scale) :
    dist (F (γ s)) (F (γ t)) ≤ G.A := by
  refine P.box (γ '' Icc t s) ?_ (isPreconnected_Icc.image _ hγ.lip.continuous.continuousOn)
    _ (mem_image_of_mem _ (left_mem_Icc.mpr hts)) ?_ _ (mem_image_of_mem _ (right_mem_Icc.mpr hts))
  · rintro _ ⟨u,hu,rfl⟩
    exact hγ.mem hz (ht.trans hu.1)
  · rintro _ ⟨u,hu,rfl⟩
    exact mem_closedBall.mpr (hfit u hu)

theorem segment (hs : HasSegments S) (hA : IsClosed A) (hne : A.Nonempty)
    (hR : infDist o A = R) (hr : r < R) (hρ : R ≤ G.ρ₀ / 2) :
    B.segment j (fun s => dist (F z) (F (γ s))) := by
  have hH := zero_lt_one.trans_le G.H_ge
  constructor
  · intro s hs' htail
    dsimp only
    rw [dist_comm, ← hγ.start]
    apply P.chord hγ hz le_rfl hs'.le
    intro u hu
    refine (P.back_le _ _ j le_rfl).trans ?_
    have hu' := hγ.step hu.1
    rw [sub_zero] at hu'
    exact (mul_le_mul_of_nonneg_left (hu'.trans hu.2) (pow_nonneg hH.le j)).trans
      (by rw [mul_comm]; exact ((le_div_iff₀ (pow_pos hH j)).mp htail).trans P.tail_le)
  intro t s ht hts _
  by_cases htz : t ≤ dist z o
  · obtain ⟨hlo,hhi,hsub⟩ := hγ.gap hne hR hr hρ hz ht htz
    refine Or.inr ⟨P.gap (γ t), (P.initial_gap hne _).trans hhi, P.gap_step hne _, ?_⟩
    intro k hk hg
    have hx := hγ.mem hz ht.le
    obtain ⟨Q⟩ := P.lift k hk _ hx hg
    obtain ⟨J,l,h,a,b,hJ,hl,hh,h0,hgap,hball⟩ :=
      Q.probe hs (P.paths k) hA hne hlo hg
    refine ⟨J,l,h,a,b,hJ,hl,hh,h0,hgap,?_⟩
    intro n u hu hsmall hu' hstep
    have hfit := hball n u hu hu'
    have hdist : dist (γ s) (γ t) ≤ u / 2 := (hγ.step hts).trans (by linarith only [hstep])
    have hv : dist (F z) (F (γ s)) - dist (F z) (F (γ t)) ≤ dist (F (γ s)) (F (γ t)) := by
      rw [dist_comm (F (γ s)), sub_le_iff_le_add']
      exact dist_triangle _ _ _
    constructor
    · rintro rfl
      refine hv.trans (P.chord hγ hz ht.le hts ?_)
      intro w hw
      have hw' : γ w ∈ closedBall (γ t) u :=
        mem_closedBall.mpr ((hγ.step hw.1).trans (by linarith only [hw.2,hstep,hu]))
      exact (mem_closedBall.mp (hfit hw')).trans (P.delta_le n)
    · intro hkj hfar
      obtain ⟨Q'⟩ := P.patch k hkj _ hx hfar n u hu ((closedBall_subset_closedBall hsmall).trans hsub) hfit
      exact Q'.germ hu hdist hv
  · have h := (not_le.mp htz).le
    apply Or.inl
    dsimp only
    rw [hγ.stop (h.trans hts), hγ.stop h, sub_self]
    exact zero_le_one.trans G.A_ge

end Distortion.DiskData
end OneSided.Charts
