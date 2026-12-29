module

public import OneSided.CyclicTracing
public import OneSided.CrossExpansive
public import OneSided.DirectMixing
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Mixing from shadowing and returns of open sets

A positive return in each nonempty open set gives itineraries of all large
lengths by connectedness. Concatenating their orbit segments makes a single
two-sided pseudo-orbit, so shadowing alone suffices for topological mixing.
A finite invariant measure of full support supplies the returns. Expansivity
also gives density of periodic points, even without connectedness.
-/

@[expose] public section

open Function Set Metric MeasureTheory Filter
namespace OneSided

variable {M : Type} [MetricSpace M] {g : M ≃ₜ M}

/-- Every nonempty open set intersects some positive iterate of itself. -/
def OpenReturns (g : M → M) : Prop :=
  ∀ U : Set M, IsOpen U → U.Nonempty → ∃ x ∈ U, ∃ n : ℕ, 0 < n ∧ g^[n] x ∈ U

theorem OpenReturns.itineraries [PreconnectedSpace M] (h : OpenReturns g)
    {r : ℝ} (hr : 0 < r) (x y : M) : ∀ᶠ n in atTop, Itinerary g 1 r n x y := by
  apply eventually_of_local_returns _ Itinerary.join (half_pos hr) _ _ x y
  · intro a b hab
    obtain ⟨w,hw,n,hn,hw'⟩ := h (ball a (r/2)) isOpen_ball ⟨a,mem_ball_self (half_pos hr)⟩
    have h₁ := (mem_ball.mp hw).trans (half_lt_self hr)
    have h₂ := mem_ball.mp hw'
    exact ⟨n,hn,.single hn w h₁ (h₂.trans (half_lt_self hr)),.single hn w h₁
      ((dist_triangle _ a _).trans_lt ((add_lt_add h₂ hab).trans_eq (add_halves r)))⟩
  · refine ⟨1,fun m hm b => ?_⟩
    obtain ⟨a,ha⟩ := g.surjective.iterate m b
    exact ⟨a,.single hm a (by simpa using hr) (by simpa [ha] using hr)⟩

private theorem orbit_step (g : M ≃ₜ M) (x : M) (k : ℤ) :
    g ((g ^ k) x) = (g ^ (k+1)) x := by
  rw [add_comm, Dynamics.homeomorph_zpow_add_apply, zpow_one]

/-- Keep the final step exact so that the next splice costs only the
sum of the two endpoint errors. -/
theorem Itinerary.pseudoOrbit {n : ℕ} {x y : M} {r δ : ℝ} (h : Itinerary g 1 r n x y)
    (hδ : 0 < δ) (hr : r + r ≤ δ) :
    0 < n ∧ ∃ ξ : ℤ → M, Dynamics.IsTwoSidedPseudoOrbit g δ ξ ∧ dist (ξ 0) x < r ∧
      dist (ξ n) y < r ∧ g (ξ (n-1)) = ξ n := by
  induction h with
  | @single n x y hn a hx hy =>
    refine ⟨hn,fun k => (g ^ k) a,⟨hδ,fun k => ?_⟩,?_,?_,?_⟩
    · rwa [orbit_step, dist_self]
    · simpa only [zpow_zero, Homeomorph.one_apply] using hx
    · simpa only [Dynamics.homeomorph_zpow_natCast_eq_iterate] using hy
    · rw [orbit_step, sub_add_cancel]
  | @snoc n m x y z _ hm a ha hz ih =>
    obtain ⟨hn, ξ, hξ, hx, hy, he⟩ := ih
    let η (k : ℤ) := if k < n then ξ k else (g ^ (k-n)) a
    have htail (k : ℤ) (hk : (n : ℤ) ≤ k) : g (η k) = η (k+1) := by
      unfold η
      rw [ite_eq_right (by omega), ite_eq_right (by omega), orbit_step, show k - n + 1 = k + 1 - n by omega]
    refine ⟨by omega, η, ⟨hδ,fun k => ?_⟩,?_,?_,?_⟩
    · rcases lt_trichotomy (k+1) (n : ℤ) with hlt | heq | hgt
      · unfold η
        rw [ite_eq_left (by omega), ite_eq_left hlt]
        exact hξ.2 k
      · unfold η
        rw [ite_eq_left (by omega), ite_eq_right (by omega), heq, sub_self, zpow_zero,
          Homeomorph.one_apply, show k = (n : ℤ)-1 by omega, he]
        exact (dist_triangle_right _ _ y).trans_lt ((add_lt_add hy ha).trans_le hr)
      · rw [htail k (by omega), dist_self]
        exact hδ
    · unfold η
      rwa [ite_eq_left (by omega)]
    · unfold η
      rw [ite_eq_right (by omega), Nat.cast_add, add_sub_cancel_left,
        Dynamics.homeomorph_zpow_natCast_eq_iterate]
      exact hz
    · rw [htail _ (by omega), sub_add_cancel]

/-- Neither compactness nor expansivity is needed in the topological step. -/
theorem mixing_of_shadowing_of_open_returns [PreconnectedSpace M]
    (hs : Dynamics.HasTwoSidedShadowing g) (h : OpenReturns g) : Mixing g := by
  rintro U V hU ⟨x,hx⟩ hV ⟨y,hy⟩
  obtain ⟨a,ha,h₁⟩ := Metric.isOpen_iff.mp hU _ hx
  obtain ⟨b,hb,h₂⟩ := Metric.isOpen_iff.mp hV _ hy
  let ε := min a b / 2
  have hε : 0 < ε := half_pos (lt_min ha hb)
  obtain ⟨δ,hδ,htrace⟩ := hs ε hε
  let r := min ε (δ / 2)
  have hr : 0 < r := lt_min hε (half_pos hδ)
  have hd : r+r ≤ δ := (add_le_add (min_le_right _ _) (min_le_right _ _)).trans_eq (add_halves δ)
  have he : ε+r ≤ min a b :=
    (add_le_add le_rfl (min_le_left _ _)).trans_eq (add_halves _)
  filter_upwards [h.itineraries hr x y] with n hn
  obtain ⟨_,ξ,hξ,hx',hy',_⟩ := hn.pseudoOrbit hδ hd
  obtain ⟨z,_,hz⟩ := htrace ξ hξ
  have h₀ := hz 0
  have hn' := hz n
  rw [zpow_zero, Homeomorph.one_apply] at h₀
  rw [Dynamics.homeomorph_zpow_natCast_eq_iterate] at hn'
  exact ⟨z,h₁ (mem_ball.mpr ((dist_triangle _ _ _).trans_lt
    ((add_lt_add h₀ hx').trans_le (he.trans (min_le_left _ _))))),
    h₂ (mem_ball.mpr ((dist_triangle _ _ _).trans_lt
    ((add_lt_add hn' hy').trans_le (he.trans (min_le_right _ _)))))⟩

theorem dense_periodic_of_topologicalAnosov (hg : Dynamics.IsTopologicalAnosov g)
    (h : OpenReturns g) : Dense (periodicPts g) := by
  intro x
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hclose⟩ := (cyclicShadowing_of_topologicalAnosov hg).closing _ (half_pos hε)
  let r := min (ε / 2) (δ / 2)
  have hr : 0 < r := lt_min (half_pos hε) (half_pos hδ)
  obtain ⟨w,hw,n,hn,hw'⟩ := h (ball x r) isOpen_ball ⟨x,mem_ball_self hr⟩
  obtain ⟨ha,hb⟩ := lt_min_iff.mp (mem_ball.mp hw)
  have he := (lt_min_iff.mp (mem_ball.mp hw')).2
  obtain ⟨p,hp,hnear⟩ := hclose n hn w
    ((dist_triangle_right _ _ x).trans_lt ((add_lt_add he hb).trans_eq (add_halves δ)))
  refine ⟨p,mk_mem_periodicPts hn hp,?_⟩
  exact (dist_triangle _ w _).trans_lt
    ((add_lt_add ((dist_comm _ _).trans_lt ha) (hnear 0 (Nat.zero_le n))).trans_eq (add_halves ε))

variable [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M}
  [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

theorem openReturns_of_invariant_measure (hm : MeasurePreserving g μ μ) : OpenReturns g := by
  intro U hU hne
  obtain ⟨x,hx,n,hn,hx'⟩ := hm.exists_mem_iterate_mem hU.measurableSet.nullMeasurableSet
    (hU.measure_pos μ hne).ne'
  exact ⟨x,hx,n,Nat.pos_of_ne_zero hn,hx'⟩

theorem mixing_of_shadowing_of_invariant_measure [PreconnectedSpace M]
    (hs : Dynamics.HasTwoSidedShadowing g) (hm : MeasurePreserving g μ μ) : Mixing g :=
  mixing_of_shadowing_of_open_returns hs (openReturns_of_invariant_measure hm)

theorem dense_periodic_of_invariant_measure (hg : Dynamics.IsTopologicalAnosov g)
    (hm : MeasurePreserving g μ μ) : Dense (periodicPts g) :=
  dense_periodic_of_topologicalAnosov hg (openReturns_of_invariant_measure hm)

namespace BlockCharts

variable [CompactSpace M] {S U : Type}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U] (B : BlockCharts g S U)

include B in
theorem mixing_of_invariant_measure [PreconnectedSpace M]
    (hm : MeasurePreserving g μ μ) : Mixing g :=
  mixing_of_shadowing_of_invariant_measure B.topologicalAnosov.2 hm

include B in
theorem dense_periodic_of_invariant_measure
    (hm : MeasurePreserving g μ μ) : Dense (periodicPts g) :=
  OneSided.dense_periodic_of_invariant_measure B.topologicalAnosov hm

end BlockCharts
end OneSided
