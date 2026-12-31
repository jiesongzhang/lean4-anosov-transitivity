module

public import OneSided.LocalRectangle
public import OneSided.LeafWindow
public import OneSided.Radial

/-!
# Admissible prefixes of an unstable slide

A prefix is a continuous rectangle of ambient points with each horizontal
slice in the appropriate stable leaf and each vertical slice in the
appropriate unstable leaf. Each prefix has its own pair of finite bounds.
There is no common bound in the definition.
-/

@[expose] public section
open Function Metric Set
namespace OneSided

variable {M : Type} [MetricSpace M] {g : M ≃ₜ M}

namespace PathAtlas

variable (A : PathAtlas g) {x y : M} {L : ℝ}

theorem push_reach (n : ℕ) (h : Reach g A.θ L x y) :
    Reach g A.θ (A.θ ^ n * L) (g^[n] x) (g^[n] y) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply', pow_succ', mul_assoc]
    exact ih.forward

theorem pull_reach (n : ℕ) (h : Reach g A.θ L x y) :
    Reach g A.θ (A.H ^ n * L) (g.symm^[n] x) (g.symm^[n] y) := by
  apply Reach.pull_iterate (n := n) _ A.nonneg h.nonneg A.H_ge A.product A.inverse
  rwa [(show LeftInverse (⇑g) (⇑g.symm) from g.right_inv).iterate n,
    (show LeftInverse (⇑g) (⇑g.symm) from g.right_inv).iterate n]

theorem push_le (n : ℕ) (h : Reach g A.θ L x y) :
    Reach g A.θ L (g^[n] x) (g^[n] y) :=
  (A.push_reach n h).mono A.nonneg
    (mul_le_of_le_one_left h.nonneg (pow_le_one₀ A.nonneg A.lt.le))

end PathAtlas

/-- The center runs along the actual unstable leaf at speed at most one. -/
structure CenterArc (U : PathAtlas g.symm) (y p : M) where
  L : ℝ
  nonneg : 0 ≤ L
  β : ℝ → M
  start : β 0 = y
  finish : β L = p
  speed : ∀ s t, Reach g.symm U.θ (dist s t) (β s) (β t)

variable {A : PathAtlas g} {U : PathAtlas g.symm} {y p : M}

namespace CenterArc

theorem continuous (c : CenterArc U y p) : Continuous c.β :=
  (LipschitzWith.mk_one (fun s t => (c.speed s t).lower)).continuous

theorem forward (c : CenterArc U y p) {H ξ s t : ℝ} {m : ℕ} (hH : U.H ≤ H)
    (hst : s ≤ t) (ht : (t-s) * H^m ≤ ξ) :
    Reach g.symm U.θ ξ (g^[m] (c.β s)) (g^[m] (c.β t)) := by
  apply (U.pull_reach m (c.speed s t)).mono U.nonneg
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst), mul_comm]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans U.H_ge) hH m)
    (sub_nonneg.mpr hst)).trans ht

theorem exists_of_asymptotic [CompactSpace M] (U : PathAtlas g.symm)
    (h : Asymptotic g.symm y p) : Nonempty (CenterArc U y p) := by
  let o := OrbitLeaf.center U p
  let z : OrbitLeaf U p := ⟨y,h⟩
  obtain ⟨γ,hγ⟩ := (OrbitLeaf.segments U p).radial o z
  refine ⟨⟨dist z o,dist_nonneg, fun t => (γ t).pt,
    congrArg OrbitLeaf.pt hγ.start, congrArg OrbitLeaf.pt (hγ.stop le_rfl), fun s t => ?_⟩⟩
  exact ((γ s).reach_dist (γ t)).mono U.nonneg (by
    simpa using hγ.lip.dist_le_mul s t)

end CenterArc

variable [CompactSpace M]

/-- A map over the moving center, with the global leaf topology in each fiber. -/
abbrev SlideMap (A : PathAtlas g) (y : M) (β : ℝ → M) :=
  ∀ t : ℝ, OrbitLeaf A y → OrbitLeaf A (β t)

structure SlidePrefix (A : PathAtlas g) (U : PathAtlas g.symm) (y : M) (β : ℝ → M)
    (r T : ℝ) (h : SlideMap A y β) : Prop where
  origin : ∀ z ∈ closedBall (OrbitLeaf.center A y) r, (h 0 z).pt = z.pt
  center : ∀ t ∈ Icc 0 T, h t (OrbitLeaf.center A y) = OrbitLeaf.center A (β t)
  continuous : ContinuousOn (fun q : ℝ × OrbitLeaf A y => (h q.1 q.2).pt)
    (Icc 0 T ×ˢ closedBall (OrbitLeaf.center A y) r)
  stable : ∃ L : ℝ, ∀ t ∈ Icc 0 T, ∀ z ∈ closedBall (OrbitLeaf.center A y) r,
    dist (h t z) (OrbitLeaf.center A (β t)) ≤ L
  unstable : ∃ K : ℝ, ∀ t ∈ Icc 0 T, ∀ z ∈ closedBall (OrbitLeaf.center A y) r,
    Reach g.symm U.θ K z.pt (h t z).pt

namespace SlidePrefix

variable {r T : ℝ} {β : ℝ → M} {h : SlideMap A y β}

theorem at_time (Q : SlidePrefix A U y β r T h) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContinuousOn (fun z => (h t z).pt) (closedBall (OrbitLeaf.center A y) r) :=
  Q.continuous.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun _ hz => ⟨ht,hz⟩)

theorem track (Q : SlidePrefix A U y β r T h) {z : OrbitLeaf A y}
    (hz : z ∈ closedBall (OrbitLeaf.center A y) r) :
    ContinuousOn (fun t => (h t z).pt) (Icc 0 T) :=
  Q.continuous.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun _ ht => ⟨ht,hz⟩)

/-- Off the required domain a total map can take the center value. -/
noncomputable def onLeaf (A : PathAtlas g) (x z : M) : OrbitLeaf A x := by
  classical
  exact if hz : Asymptotic g z x then ⟨z,hz⟩ else OrbitLeaf.center A x

omit [CompactSpace M] in
theorem onLeaf_pt {x z : M} (hz : Asymptotic g z x) : (onLeaf A x z).pt = z := by
  classical
  rw [onLeaf, dite_eq_left hz]

theorem initial (A : PathAtlas g) (U : PathAtlas g.symm) (hβ : β 0 = y) (r : ℝ) :
    ∃ h : SlideMap A y β, SlidePrefix A U y β r 0 h := by
  let h : SlideMap A y β := fun t z => onLeaf A (β t) z.pt
  have e (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 0) (z : OrbitLeaf A y) :
      (h t z).pt = z.pt := onLeaf_pt (by
    rw [le_antisymm ht.2 ht.1,hβ]
    exact z.stable)
  refine ⟨h, fun z _ => e 0 ⟨le_rfl,le_rfl⟩ z, ?_, ?_, ⟨r,?_⟩, ⟨0,?_⟩⟩
  · intro t ht
    exact OrbitLeaf.ext ((e t ht _).trans (by
      change y = β t
      rw [le_antisymm ht.2 ht.1,hβ]))
  · exact (OrbitLeaf.continuous_pt.comp continuous_snd).continuousOn.congr
      (fun q hq => e q.1 hq.1 q.2)
  · intro t ht z hz
    apply OrbitLeaf.dist_le
    rw [e t ht z]
    change Reach g A.θ r z.pt (β t)
    rw [le_antisymm ht.2 ht.1,hβ]
    exact (z.reach_dist (OrbitLeaf.center A y)).mono A.nonneg (mem_closedBall.mp hz)
  · intro t ht z _
    rw [e t ht z]
    exact Reach.refl _ _ _

end SlidePrefix
end OneSided
