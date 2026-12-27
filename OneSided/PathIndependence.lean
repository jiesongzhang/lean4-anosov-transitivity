module

public import OneSided.Canonical
public import Mathlib.Topology.Compactness.Lindelof
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Uniqueness of transports (Lemma 7.1)

The coincidence-set proof uses a preconnected source leaf with its own
topology. At a coincidence, forward plaque bounds and backward control of
tracks leave finitely many intermediate iterates to check. Expansivity then
gives local equality.

A separate argument establishes countability of global intersections and
constancy of continuously varying endpoints in a fixed intersection.
Neither argument constructs a lift or a covering map.
-/

@[expose] public section

namespace OneSided
open Filter Topology Set TopologicalSpace
variable {M : Type} [MetricSpace M] {g : M ≃ₜ M} {c : ℝ}
    {X : Type*} [TopologicalSpace X]

/-- If the two tails are uniformly close near a coincidence, continuity
controls the remaining finite window and expansivity forces equality. -/
theorem eventuallyEq_of_close_tails (he : Dynamics.IsTwoSidedExpansiveWith c g)
    {F H : X → M} (hF : Continuous F) (hH : Continuous H) {z : X} (hz : F z = H z)
    (N : ℕ) (ht : ∀ᶠ w in 𝓝 z, ∀ n : ℕ, N ≤ n →
      dist ((g ^ (n : ℤ)) (F w)) ((g ^ (n : ℤ)) (H w)) ≤ c ∧
      dist ((g ^ (-(n : ℤ))) (F w)) ((g ^ (-(n : ℤ))) (H w)) ≤ c) :
    F =ᶠ[𝓝 z] H := by
  have short (n : ℤ) : ∀ᶠ w in 𝓝 z, dist ((g ^ n) (F w)) ((g ^ n) (H w)) ≤ c := by
    have hc := ((g ^ n).continuous.comp hF).dist ((g ^ n).continuous.comp hH)
    exact (hc.continuousAt.eventually (gt_mem_nhds (by simpa [hz] using he.1))).mono
      (fun _ h => le_of_lt h)
  have hfin : ∀ᶠ w in 𝓝 z, ∀ n : Fin N,
      dist ((g ^ (n.val : ℤ)) (F w)) ((g ^ (n.val : ℤ)) (H w)) ≤ c ∧
      dist ((g ^ (-(n.val : ℤ))) (F w)) ((g ^ (-(n.val : ℤ))) (H w)) ≤ c :=
    eventually_all.mpr fun n => (short n.val).and (short (-(n.val : ℤ)))
  filter_upwards [ht, hfin] with w hw hsmall
  have hall (n : ℕ) := if h : N ≤ n then hw n h else hsmall ⟨n, lt_of_not_ge h⟩
  apply he.2
  intro n
  cases n with
  | ofNat k => exact (hall k).1
  | negSucc k => exact (hall (k + 1)).2

/-- Orbit estimates on one transport. The source is parametrized by
`base`. Locally, nearby images lie in one stable plaque. The backward
tracks from the source to the image are uniformly short after some
time depending on the neighborhood. -/
structure TransportBounds (g : M ≃ₜ M) (c : ℝ) (base F : X → M) : Prop where
  continuous : Continuous F
  plaque : ∀ z, ∀ᶠ w in 𝓝 z, ∀ n : ℕ,
    dist ((g ^ (n : ℤ)) (F w)) ((g ^ (n : ℤ)) (F z)) ≤ c / 2
  tracks : ∀ z, ∃ N : ℕ, ∀ᶠ w in 𝓝 z, ∀ n : ℕ, N ≤ n →
    dist ((g ^ (-(n : ℤ))) (F w)) ((g ^ (-(n : ℤ))) (base w)) ≤ c / 2

/-- A continuous map into an intrinsic stable leaf satisfies the required
bounds if its tracks shrink exponentially with locally bounded prefactor.
The forward estimate at time zero also gives continuity of the inclusion. -/
theorem TransportBounds.of_intrinsic {Y : Type*} [MetricSpace Y]
    {base : X → M} {F : X → Y} {j : Y → M} {θ : ℝ}
    (hc : 0 < c) (hθ : 0 ≤ θ) (hθ' : θ < 1) (hF : Continuous F)
    (hs : ∀ u v, ∀ n : ℕ, dist (g^[n] (j u)) (g^[n] (j v)) ≤ dist u v)
    (hu : ∀ z, ∃ B : ℝ, ∀ᶠ w in 𝓝 z, ∀ n : ℕ,
      dist (g.symm^[n] (j (F w))) (g.symm^[n] (base w)) ≤ θ ^ n * B) :
    TransportBounds g c base (j ∘ F) := by
  have hj : Continuous j := by
    apply Metric.continuous_iff.mpr
    exact fun u ε hε => ⟨ε, hε, fun v hv => (hs _ _ 0).trans_lt hv⟩
  refine ⟨hj.comp hF, ?_, ?_⟩
  · intro z
    filter_upwards [hF.continuousAt (Metric.ball_mem_nhds (F z) (half_pos hc))] with w hw
    intro n
    rw [Dynamics.homeomorph_zpow_natCast_eq_iterate, Dynamics.homeomorph_zpow_natCast_eq_iterate]
    exact (hs _ _ n).trans (Metric.mem_ball.mp hw).le
  · intro z
    obtain ⟨B, hB⟩ := hu z
    have hp : Tendsto (fun n : ℕ => θ ^ n * B) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ hθ').mul_const B
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hp.eventually (gt_mem_nhds (half_pos hc)))
    refine ⟨N, hB.mono fun w hw n hn => ?_⟩
    rw [← Dynamics.homeomorph_symm_zpow_apply, ← Dynamics.homeomorph_symm_zpow_apply,
      Dynamics.homeomorph_zpow_natCast_eq_iterate, Dynamics.homeomorph_zpow_natCast_eq_iterate]
    exact (hw n).trans (hN n hn).le

private theorem half_dist {x y z : M} (hx : dist x z ≤ c / 2) (hy : dist y z ≤ c / 2) :
    dist x y ≤ c := by
  exact (dist_triangle_right x y z).trans ((add_le_add hx hy).trans_eq (add_halves c))

/-- A pair of transports agreeing at one point agree everywhere. Taking
the common point to be the starting point gives path independence, even
without a specified homotopy between the two paths. -/
theorem transport_eq_of_agree [PreconnectedSpace X]
    (he : Dynamics.IsTwoSidedExpansiveWith c g) {base F H : X → M}
    (hF : TransportBounds g c base F) (hH : TransportBounds g c base H)
    {z : X} (hz : F z = H z) : F = H := by
  have hopen : IsOpen {w | F w = H w} := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    change F x = H x at hx
    obtain ⟨N, hN⟩ := hF.tracks x
    obtain ⟨P, hP⟩ := hH.tracks x
    apply eventuallyEq_of_close_tails he hF.continuous hH.continuous hx (max N P)
    filter_upwards [hF.plaque x, hH.plaque x, hN, hP] with w a b d e
    intro n hn
    refine ⟨half_dist (a n) ?_, half_dist (d n (le_of_max_le_left hn))
      (e n (le_of_max_le_right hn))⟩
    rw [hx]
    exact b n
  have hall := IsClopen.eq_univ ⟨isClosed_eq hF.continuous hH.continuous, hopen⟩ ⟨z, hz⟩
  funext w
  exact show w ∈ {x | F x = H x} by rw [hall]; exact mem_univ w

section Slices
variable [PreconnectedSpace X] {base : X → M}
    {U : X → Type*} {incl : ∀ x, U x → M} (T : ∀ x, U x → ∀ z, U z)

/-- For a normalized choice of transport, exchanging the two source
points gives inverse maps between the corresponding unstable fibers.
No continuity in the transverse parameter is needed for this identity. -/
theorem transport_slice_inverse (he : Dynamics.IsTwoSidedExpansiveWith c g)
    (hinj : ∀ x, Function.Injective (incl x))
    (hT : ∀ x y, TransportBounds g c base (fun z => incl z (T x y z)))
    (hnorm : ∀ x y, T x y x = y) (x z : X) (y : U x) :
    T z (T x y z) x = y := by
  have hagree := transport_eq_of_agree he (hT z (T x y z)) (hT x y)
    (z := z) (congrArg (incl z) (hnorm z (T x y z)))
  exact (hinj x (congrFun hagree x)).trans (hnorm x y)

/-- In the intrinsic unstable topologies, transverse continuity for all
slices gives continuity of both directions of the slice equivalence. -/
def transportSliceHomeomorph [∀ x, TopologicalSpace (U x)]
    (he : Dynamics.IsTwoSidedExpansiveWith c g)
    (hinj : ∀ x, Function.Injective (incl x))
    (hT : ∀ x y, TransportBounds g c base (fun z => incl z (T x y z)))
    (hnorm : ∀ x y, T x y x = y)
    (hcont : ∀ x z, Continuous (fun y => T x y z)) (x z : X) : U x ≃ₜ U z where
  toFun y := T x y z
  invFun w := T z w x
  left_inv := transport_slice_inverse T he hinj hT hnorm x z
  right_inv := transport_slice_inverse T he hinj hT hnorm z x
  continuous_toFun := hcont x z
  continuous_invFun := hcont z x

end Slices

/-- Two orbit tails, starting at the same threshold. The threshold is
fixed on each block but can vary across the global intersection. -/
def tailBlock (g : M ≃ₜ M) (c : ℝ) (x y : M) (N : ℕ) : Set M :=
  {z | ∀ n : ℕ, N ≤ n →
    dist ((g ^ (n : ℤ)) x) ((g ^ (n : ℤ)) z) ≤ c / 2 ∧
    dist ((g ^ (-(n : ℤ))) y) ((g ^ (-(n : ℤ))) z) ≤ c / 2}

theorem tailBlock_discrete (he : Dynamics.IsTwoSidedExpansiveWith c g)
    (x y : M) (N : ℕ) : IsDiscrete (tailBlock g c x y N) := by
  rw [isDiscrete_iff_discreteTopology, discreteTopology_iff_singleton_mem_nhds]
  intro z
  have hloc : (fun w : tailBlock g c x y N => w.val) =ᶠ[𝓝 z] (fun _ => z.val) := by
    apply eventuallyEq_of_close_tails he continuous_subtype_val continuous_const rfl N
    exact Eventually.of_forall fun w n hn => by
      obtain ⟨a, b⟩ := w.property n hn
      obtain ⟨d, e⟩ := z.property n hn
      rw [dist_comm] at a b d e
      exact ⟨half_dist a d, half_dist b e⟩
  exact hloc.mono fun _ h => Subtype.ext h

/-- Compactness upgrades discreteness at each threshold to finiteness. -/
theorem tailBlock_finite [CompactSpace M] (he : Dynamics.IsTwoSidedExpansiveWith c g)
    (x y : M) (N : ℕ) : (tailBlock g c x y N).Finite := by
  have hclosed : IsClosed (tailBlock g c x y N) := by
    unfold tailBlock
    simp only [ofPred_forall]
    refine isClosed_iInter fun n => isClosed_iInter fun _ => ?_
    rw [ofPred_and]
    exact (isClosed_le (continuous_const.dist (g ^ (n : ℤ)).continuous) continuous_const).inter
      (isClosed_le (continuous_const.dist (g ^ (-(n : ℤ))).continuous) continuous_const)
  exact hclosed.isCompact.finite (tailBlock_discrete he x y N)

/-- Countability holds even without compactness in a second countable space.
In particular it holds on every compact metric space. -/
theorem leaf_intersection_countable [SecondCountableTopology M]
    (he : Dynamics.IsTwoSidedExpansiveWith c g) (x y : M) :
    (Dynamics.stableSet g x ∩ Dynamics.unstableSet g y).Countable := by
  have hc (N : ℕ) : (tailBlock g c x y N).Countable :=
    IsLindelof.of_coe.countable_of_isDiscrete (tailBlock_discrete he x y N)
  apply (countable_iUnion hc).mono
  rintro z ⟨hs, hu⟩
  rw [Dynamics.mem_stableSet_iff] at hs
  rw [Dynamics.mem_unstableSet_iff] at hu
  have hp := half_pos he.1
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hs.eventually (gt_mem_nhds hp)).and (hu.eventually (gt_mem_nhds hp)))
  exact mem_iUnion.mpr ⟨N, fun n hn => ⟨(hN n hn).1.le, (hN n hn).2.le⟩⟩

/-- An alternative uniqueness criterion. A continuous deformation of
endpoints inside one fixed global intersection is constant. -/
theorem constant_of_leaf_intersection [SecondCountableTopology M] [PreconnectedSpace X]
    (he : Dynamics.IsTwoSidedExpansiveWith c g) {x y : M} {F : X → M} (hF : Continuous F)
    (hmem : ∀ t, F t ∈ Dynamics.stableSet g x ∩ Dynamics.unstableSet g y)
    (s t : X) : F s = F t := by
  have hsub := (leaf_intersection_countable he x y).isTotallyDisconnected
    (range F) (range_subset_iff.mpr hmem) (isPreconnected_range hF)
  exact hsub (mem_range_self s) (mem_range_self t)

end OneSided
