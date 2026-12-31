module

public import OneSided.Plaques
public import OneSided.Geometry
public import OneSided.Tracks
public import OneSided.Growth

/-!
# Continuation with a uniform bound

An admissible object is only a prefix of a slide. The box hypotheses allow
one step after contracting this prefix. Their constants are fixed before the
radius of the source disk has been chosen. In particular no continuation,
uniform boundedness, or compactness of a family of prefixes is assumed.
-/

@[expose] public section

open Set Function Metric

namespace OneSided

variable {M : Type} [MetricSpace M] {g : M ≃ₜ M} {d : ℕ} {D : ℕ → ℝ}

/-- Local data on a track in the m-th forward image, with its successive
pullbacks. The paths are measured intrinsically, with no speed bound on
the transported path. The last distance dominates ambient displacement. -/
def BoxTrace (θ H A ξ T : ℝ) (m j : ℕ) (w : ℝ) : Prop :=
  ∃ (Y : ℕ → Type) (metric : ∀ i, MetricSpace (Y i)) (p : ∀ i, ℝ → Y i),
  letI := metric
  w ≤ dist (p (m + j) 0) (p (m + j) T) ∧
  (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → (t - s) * H ^ m ≤ ξ → dist (p 0 s) (p 0 t) ≤ A) ∧
  ∀ k < m + j, ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → (t - s) * H ^ m ≤ ξ →
    dist (p (k + 1) s) (p (k + 1) t) ≤ θ * dist (p k s) (p k t)

/-- Local inputs for the path starting at y and ending at p. Time is
arclength. A prefix of duration T is recorded in the target stable leaves.
All assertions about it use only times in [0,T] and points in the disk.
The predicate 'valid' specifies the chosen germs of local holonomy. -/
structure Transport (P : Repeller g) (W : Plaques g) (G : Charts d D) (y p : M) (R : ℝ) where
  touch : ∃ z, dist z (W.o y) = R ∧ W.incl y z ∉ P.basin
  interior : ∀ z ∈ ball (W.o y) R, W.incl y z ∈ P.basin
  unit : R ≤ 1
  margin : R ≤ G.ρ₀ / 2
  L : ℝ
  length_nonneg : 0 ≤ L
  β : ℝ → M
  start : β 0 = y
  finish : β L = p
  θ : ℝ
  ξ : ℝ
  η : ℝ
  pos : 0 < θ
  lt : θ < 1
  box_pos : 0 < ξ
  short_pos : 0 < η
  jac : G.Distortion
  boxes : 1 + 1 / ξ ≤ G.A
  valid : ℝ → ℝ → (∀ t : ℝ, W.S y → W.S (β t)) → Prop
  initial : ∀ r ∈ Ioo 0 R, ∃ h, valid r 0 h
  origin : ∀ r T h, valid r T h → ∀ z ∈ closedBall (W.o y) r,
    W.incl (β 0) (h 0 z) = W.incl y z
  center : ∀ r T h, valid r T h → ∀ t ∈ Icc 0 T, h t (W.o y) = W.o (β t)
  continuous : ∀ r T h, valid r T h → ∀ z ∈ closedBall (W.o y) r,
    ContinuousOn (fun t => W.incl (β t) (h t z)) (Icc 0 T)
  /-- Only a separate bound for each already constructed prefix is required.
  The uniform estimate independent of the prefix is proved below. -/
  bounded : ∀ r T h, valid r T h → ∃ L : ℝ, ∀ t ∈ Icc 0 T, ∀ z ∈ closedBall (W.o y) r,
    dist (h t z) (W.o (β t)) ≤ L
  /-- One-box existence. No assertion is made for a full path of arbitrary length. -/
  extend : ∀ r ∈ Ioo 0 R, ∀ T ∈ Icc 0 L, ∀ h, valid r T h → ∀ m : ℕ,
    (∀ z ∈ closedBall (W.o y) r, θ ^ m * dist (h T z) (W.o (β T)) ≤ ξ) →
    ∀ S ∈ Icc T L, (S - T) * G.H ^ m ≤ ξ →
      ∃ h', valid r S h' ∧ ∀ t ∈ Icc 0 T, ∀ z ∈ closedBall (W.o y) r, h' t z = h t z
  /-- Box displacement on a short iterated center arc, with contraction
  on the pulled-back plaques. -/
  trace : ∀ r ∈ Ioo 0 R, ∀ T ∈ Icc 0 L, ∀ h, valid r T h → ∀ m : ℕ,
    (∀ t ∈ Icc 0 T, ∀ z ∈ closedBall (W.o y) r, θ ^ m * dist (h t z) (W.o (β t)) ≤ ξ) →
    ∀ j : ℕ, ∀ t ∈ Icc 0 T, ∀ z ∈ closedBall (W.o y) r,
      BoxTrace θ G.H G.A ξ t m j
        (dist (g.symm^[j] (W.incl y z)) (g.symm^[j] (W.incl (β t) (h t z))))
  /-- A short prefix supplies local box, speed, and chart data on its disk. -/
  disks : ∀ r ∈ Ioo 0 R, ∀ T ∈ Icc 0 L, ∀ h, valid r T h → ∀ j : ℕ,
    (∀ t ∈ Icc 0 T, ∀ z ∈ closedBall (W.o y) r,
      dist (g.symm^[j] (W.incl y z)) (g.symm^[j] (W.incl (β t) (h t z))) < η) →
    ∀ t ∈ Icc 0 T, Nonempty (jac.DiskData j (h t) (W.o y) r (W.incl y ⁻¹' P.basinᶜ))

namespace Transport

variable {P : Repeller g} {W : Plaques g} {G : Charts d D} {y p : M} {R : ℝ}
  (F : Transport P W G y p R)

abbrev Map := ∀ t : ℝ, W.S y → W.S (F.β t)

def distances (r T : ℝ) (h : F.Map) : Set ℝ :=
  {x | ∃ t ∈ Icc 0 T, ∃ z ∈ closedBall (W.o y) r, x = dist (h t z) (W.o (F.β t))}

noncomputable def size (r T : ℝ) (h : F.Map) : ℝ := 1 + sSup (F.distances r T h)

def Short (r T : ℝ) (h : F.Map) (j : ℕ) (η : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ z ∈ closedBall (W.o y) r,
    dist (g.symm^[j] (W.incl y z)) (g.symm^[j] (W.incl (F.β t) (h t z))) < η

variable {r T : ℝ} {h : F.Map}

theorem dist_nonempty (hr : r ∈ Ioo 0 R) (hT : T ∈ Icc 0 F.L) (hh : F.valid r T h) :
    0 ∈ F.distances r T h := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT.1⟩
  exact ⟨0, h0, W.o y, mem_closedBall_self hr.1.le, by rw [F.center r T h hh 0 h0, dist_self]⟩

/-- The previous joint continuity hypothesis suffices for the weaker
single-prefix bound. It remains useful for other slide constructions. -/
theorem bounded_of_continuous {β : ℝ → M} {k : ∀ t : ℝ, W.S y → W.S (β t)}
    (hc : ContinuousOn (fun q : ℝ × W.S y => dist (k q.1 q.2) (W.o (β q.1)))
      (Icc 0 T ×ˢ closedBall (W.o y) r)) :
    ∃ L : ℝ, ∀ t ∈ Icc 0 T, ∀ z ∈ closedBall (W.o y) r,
      dist (k t z) (W.o (β t)) ≤ L := by
  obtain ⟨L,hL⟩ := (isCompact_Icc.prod (isCompact_closedBall _ _)).bddAbove_image hc
  exact ⟨L, fun t ht z hz => hL ⟨(t,z), ⟨ht,hz⟩, rfl⟩⟩

theorem dist_bound (hh : F.valid r T h) : BddAbove (F.distances r T h) := by
  obtain ⟨L,hL⟩ := F.bounded r T h hh
  refine ⟨L,?_⟩
  rintro x ⟨t, ht, z, hz, rfl⟩
  exact hL t ht z hz

theorem size_ge (hr : r ∈ Ioo 0 R) (hT : T ∈ Icc 0 F.L) (hh : F.valid r T h) :
    1 ≤ F.size r T h :=
  le_add_of_nonneg_right (le_csSup (F.dist_bound hh) (F.dist_nonempty hr hT hh))

theorem le_size (hh : F.valid r T h) {t : ℝ} (ht : t ∈ Icc 0 T)
    {z : W.S y} (hz : z ∈ closedBall (W.o y) r) :
    dist (h t z) (W.o (F.β t)) ≤ F.size r T h :=
  (le_csSup (F.dist_bound hh) (show dist (h t z) (W.o (F.β t)) ∈ F.distances r T h
    from ⟨t, ht, z, hz, rfl⟩)).trans (le_add_of_nonneg_left zero_le_one)

theorem shorten (hr : r ∈ Ioo 0 R) (hT : T ∈ Icc 0 F.L) (hh : F.valid r T h)
    {m j : ℕ} {η : ℝ} (hm : F.θ ^ m * F.size r T h ≤ F.ξ)
    (hj : G.A ^ 2 * (1 + F.L) * G.H ^ m * F.θ ^ (m + j) < η) : F.Short r T h j η := by
  intro t ht z hz
  have ht' := F.pos
  have hA := zero_lt_one.trans_le G.A_ge
  have hall := F.trace r hr T hT h hh m
    (fun _ ht _ hz => (mul_le_mul_of_nonneg_left (F.le_size hh ht hz) (by positivity)).trans hm)
  obtain ⟨Y, metric, v, hw, hbox, hc⟩ := hall j t ht z hz
  let := metric
  have step := TrackChain.of_arclength Y v G.H_ge F.box_pos F.boxes ht.1
    (ht.2.trans hT.2) hw hbox hc
  exact lt_of_le_of_lt (step.bound F.pos hA) hj

/-- Measure the distance to the actual complement of the basin and apply
the local disk estimates to a minimizing path, stopped at the center. -/
theorem segments (r : ℝ) (hr : r ∈ Ioo 0 R) (T : ℝ) (hT : T ∈ Icc 0 F.L)
    (h : F.Map) (hh : F.valid r T h) (j : ℕ) (hshort : F.Short r T h j F.η)
    (t : ℝ) (ht : t ∈ Icc 0 T) (z : W.S y) (hz : z ∈ closedBall (W.o y) r) :
    ∃ γ : ℝ → W.S y, γ 0 = z ∧ γ 1 = W.o y ∧
      (∀ s ∈ Icc (0 : ℝ) 1, dist (γ s) (W.o y) = max (dist z (W.o y) - s) 0) ∧
      F.jac.segment j (fun s => dist (h t z) (h t (γ s))) := by
  let A := W.incl y ⁻¹' P.basinᶜ
  have hA : IsClosed A := P.open_basin.isClosed_compl.preimage (W.cont y)
  obtain ⟨w, hd, hw⟩ := F.touch
  have hR : infDist (W.o y) A = R :=
    first_distance ⟨w, hw, hd⟩ (fun x hx h => h (F.interior x hx))
  obtain ⟨Q⟩ := F.disks r hr T hT h hh j hshort t ht
  obtain ⟨γ,hγ⟩ := (W.paths y).radial (W.o y) z
  exact ⟨γ, hγ.start, hγ.stop ((mem_closedBall.mp hz).trans (hr.2.le.trans F.unit)),
    fun s hs => hγ.radius s hs.1,
    Q.segment hγ hz (W.paths y) hA ⟨w,hw⟩ hR hr.2 F.margin⟩

/-- Estimate for every prefix, before knowing that all prefixes exist. -/
theorem uniform (hs : Subexp D) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ r ∈ Ioo 0 R, ∀ T ∈ Icc 0 F.L, ∀ h,
      F.valid r T h → F.size r T h ≤ K * (1 + F.L) ^ ε := by
  obtain ⟨C, hC, hd⟩ := G.diameter
  have hA := zero_lt_one.trans_le G.A_ge
  obtain ⟨a, b, c, htimes⟩ := short_track_times F.pos F.lt G.H_ge F.box_pos F.short_pos
    (by positivity : 0 < G.A ^ 2)
  obtain ⟨K, hK, hgrowth⟩ := growth_bound G.lower hs d (a := a) (b := b) (c := c) hC hε
  refine ⟨K, hK, fun r hr T hT h hh => ?_⟩
  have hx := F.size_ge hr hT hh
  obtain ⟨m, j, hm, hj, ht⟩ := htimes F.L _ F.length_nonneg hx
  have hshort := F.shorten hr hT hh hm hj
  apply hgrowth _ _ j F.length_nonneg hx ht
  apply add_le_add le_rfl
  apply csSup_le (show (F.distances r T h).Nonempty from ⟨_, F.dist_nonempty hr hT hh⟩)
  rintro x ⟨t, h₁, z, h₂, rfl⟩
  obtain ⟨γ, _, hend, _, hseg⟩ := F.segments r hr T hT h hh j hshort t h₁ z h₂
  simpa only [hend, F.center r T h hh t h₁] using hd _ _ (F.jac.profile hseg)

end Transport
end OneSided
