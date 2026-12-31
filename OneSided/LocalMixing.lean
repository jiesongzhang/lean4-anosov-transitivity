module

public import OneSided.ConservativeMixing

/-!
# Mixing and prescribed periods from transitivity

A positive return to an open set follows by starting a transitive orbit
segment in its image. On a preconnected space, shadowing then gives mixing.
For a nontrivial space, a long excursion near a separate periodic orbit
forces a prescribed return time to be the least period.
-/

@[expose] public section

open Function Set Metric Filter
namespace OneSided

variable {M : Type} [MetricSpace M] {g : M ≃ₜ M}

theorem openReturns_of_transitive (ht : Transitive g) : OpenReturns g := by
  intro W hW hw
  obtain ⟨n, _, ⟨x, hx, rfl⟩, hn⟩ :=
    transitive_iff.mp ht (g '' W) W (g.isOpenMap W hW) (hw.image g) hW hw
  exact ⟨x, hx, n+1, Nat.succ_pos _, hn⟩

variable {f : M → M}

/-- Every sufficiently large natural number is a return time of a periodic
point in the prescribed open set. This includes singleton spaces. -/
theorem Mixing.eventually_periodic (hm : Mixing f) (hs : CyclicShadowing f)
    {W : Set M} (hW : IsOpen W) (hw : W.Nonempty) :
    ∀ᶠ n : ℕ in atTop, ∃ p ∈ W, IsPeriodicPt f n p := by
  obtain ⟨x,hx⟩ := hw
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp hW x hx
  obtain ⟨δ,hδ,hclose⟩ := hs.closing _ (half_pos hε)
  let r := min (ε/2) (δ/2)
  have hr : 0 < r := lt_min (half_pos hε) (half_pos hδ)
  have hu : (ball x r).Nonempty := ⟨x,mem_ball_self hr⟩
  filter_upwards [hm _ _ isOpen_ball hu isOpen_ball hu, eventually_gt_atTop 0] with n h hn
  obtain ⟨w,hw,hw'⟩ := h
  obtain ⟨ha,hb⟩ := lt_min_iff.mp (mem_ball.mp hw)
  have he := (lt_min_iff.mp (mem_ball.mp hw')).2
  obtain ⟨p,hp,hnear⟩ := hclose n hn w
    ((dist_triangle_right _ _ x).trans_lt ((add_lt_add he hb).trans_eq (add_halves δ)))
  refine ⟨p,hsub (mem_ball.mpr ?_),hp⟩
  have hw : dist p w < ε / 2 := (dist_comm _ _).trans_lt (hnear 0 (Nat.zero_le n))
  exact (dist_triangle _ w _).trans_lt ((add_lt_add hw ha).trans_eq (add_halves ε))

/-- Periodic tracing on a natural-number interval, allowing small errors
both in its steps and in the return from the endpoint to the start. -/
theorem CyclicShadowing.trace_path (hs : CyclicShadowing f) (η : ℝ) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, 0 < n → ∀ q : ℕ → M, dist (q n) (q 0) < δ →
      (∀ i < n, dist (f (q i)) (q (i+1)) < δ) →
      ∃ p, IsPeriodicPt f n p ∧ ∀ i < n, dist (f^[i] p) (q i) < η := by
  obtain ⟨δ,hδ,hshadow⟩ := hs η hη
  refine ⟨δ/2,half_pos hδ,?_⟩
  rintro (_ | n) hn q hq hstep
  · exact absurd hn (lt_irrefl _)
  let u : Fin (n+1) → M := fun i => q i.val
  have hu : ∀ i, dist (f (u i)) (u (finRotate (n+1) i)) < δ := by
    rintro ⟨i,hi⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
    · rw [finRotate_of_lt hlt]
      exact (hstep i hi).trans (half_lt_self hδ)
    · rw [finRotate_last']
      exact (dist_triangle _ (q (i+1)) _).trans_lt
        ((add_lt_add (hstep i hi) hq).trans_eq (add_halves δ))
  obtain ⟨j,hj,hnear⟩ := hshadow (n+1) hn u hu
  have horbit (i : ℕ) (hi : i < n+1) : f^[i] (j 0) = j ⟨i,hi⟩ := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [iterate_succ_apply', ih (by omega), ← hj, finRotate_of_lt (by omega : i < n)]
  refine ⟨j 0,?_,fun i hi => by rw [horbit i hi]; exact hnear ⟨i,hi⟩⟩
  change f^[n+1] (j 0) = j 0
  rw [iterate_succ_apply', horbit n (by omega), ← hj, finRotate_last']
  rfl

omit [MetricSpace M] in
/-- A proper divisor of `n` would give a return in the middle interval. -/
private theorem minimalPeriod_of_avoidance {n L : ℕ} {p : M} (hp : IsPeriodicPt f n p)
    (hn : 4 * L < n) (h : ∀ i : ℕ, L ≤ i → i < n-L → f^[i] p ≠ p) :
    minimalPeriod f p = n := by
  by_contra hne
  let d := minimalPeriod f p
  have hd : 0 < d := hp.minimalPeriod_pos (by omega)
  have hd' : d < n := lt_of_le_of_ne (hp.minimalPeriod_le (by omega)) hne
  have hhalf : d ≤ n-d :=
    Nat.le_of_dvd (by omega) (Nat.dvd_sub hp.minimalPeriod_dvd (dvd_refl d))
  have := Nat.mod_add_div L d
  have := Nat.mod_lt L hd
  exact h (d * (L/d+1)) (by rw [Nat.mul_succ]; omega) (by rw [Nat.mul_succ]; omega)
    ((isPeriodicPt_minimalPeriod f p).mul_const _)

/-- An open set in a mixing system contains a point which does not
return at a given positive time. -/
private theorem exists_nonreturn [Nontrivial M] (hm : Mixing f)
    {W : Set M} (hW : IsOpen W) (hw : W.Nonempty) {k : ℕ} (hk : 0 < k) :
    ∃ x ∈ W, ¬IsPeriodicPt f k x := by
  obtain ⟨x,hx⟩ := hw
  obtain ⟨y,hy⟩ := exists_ne x
  obtain ⟨V,T,hV,hT,hxV,hyT,hdis⟩ := t2_separation hy.symm
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (hm (W ∩ V) T (hW.inter hV) ⟨x,hx,hxV⟩ hT ⟨y,hyT⟩)
  obtain ⟨z,⟨hz,hzV⟩,hzT⟩ := hN (k*N) (Nat.le_mul_of_pos_left _ hk)
  refine ⟨z,hz,fun h => ?_⟩
  have he : f^[k*N] z = z := h.mul_const N
  rw [he] at hzT
  exact Set.disjoint_left.mp hdis hzV hzT

/-- Join a neighborhood of `x` to a periodic orbit and back with two
segments of length `L`. Mixing supplies the same length for every possible
exit phase of the middle segment. -/
private theorem excursions (hm : Mixing f) (x : M) {a : M} {k : ℕ} (hk : 0 < k)
    (ha : IsPeriodicPt f k a) {r : ℝ} (hr : 0 < r) :
    ∃ L : ℕ, ∀ n : ℕ, 4 * L < n → ∃ q : ℕ → M,
      dist (q 0) x < r ∧ dist (q n) x < r ∧
      (∀ i < n, dist (f (q i)) (q (i+1)) < r) ∧
      ∀ i : ℕ, L ≤ i → i < n-L → q i = f^[i-L] a := by
  have hm' (y z : M) : ∀ᶠ j : ℕ in atTop, ∃ u, dist u y < r ∧ dist (f^[j] u) z < r :=
    hm (ball y r) (ball z r) isOpen_ball ⟨y,mem_ball_self hr⟩ isOpen_ball
      ⟨z,mem_ball_self hr⟩
  have hback : ∀ᶠ j : ℕ in atTop, ∀ i : Fin k,
      ∃ v, dist v (f^[i.val] a) < r ∧ dist (f^[j] v) x < r :=
    eventually_all.mpr fun i => hm' _ _
  obtain ⟨L,⟨u,hu,hua⟩,hv,hL⟩ :=
    ((hm' x a).and (hback.and (eventually_gt_atTop 0))).exists
  refine ⟨L,fun n hn => ?_⟩
  obtain ⟨v,hva,hv'⟩ := hv ⟨(n-L-L) % k, Nat.mod_lt _ hk⟩
  change dist v (f^[(n-L-L) % k] a) < r at hva
  rw [ha.iterate_mod_apply] at hva
  let q : ℕ → M := fun i =>
    if i < L then f^[i] u else if i < n-L then f^[i-L] a else f^[i-(n-L)] v
  refine ⟨q,?_,?_,?_,?_⟩
  · simpa only [q,ite_eq_left hL,iterate_zero_apply] using hu
  · simp only [q, ite_eq_right (show ¬n < L by omega), ite_eq_right (show ¬n < n-L by omega),
      show n-(n-L) = L by omega]
    exact hv'
  · intro i hi
    unfold q
    by_cases h : i < L
    · rw [ite_eq_left h]
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt h) with h' | h'
      · rwa [ite_eq_left h', iterate_succ_apply',dist_self]
      · rw [ite_eq_right (by omega),ite_eq_left (by omega),← iterate_succ_apply' f i u,h',
          show i+1-L = 0 by omega,iterate_zero_apply]
        exact hua
    rw [ite_eq_right h,ite_eq_right (by omega : ¬i+1 < L)]
    by_cases h' : i < n-L
    · rw [ite_eq_left h']
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt h') with h'' | h''
      · rwa [ite_eq_left h'', show i+1-L = i-L+1 by omega,iterate_succ_apply',dist_self]
      · rw [ite_eq_right (by omega), show i+1-(n-L) = 0 by omega, iterate_zero_apply,
          ← iterate_succ_apply' f (i-L) a, show (i-L).succ = n-L-L by omega,dist_comm]
        exact hva
    rwa [ite_eq_right h',ite_eq_right (by omega),show i+1-(n-L) = i-(n-L)+1 by omega,
      iterate_succ_apply',dist_self]
  · intro i hi hi'
    simp only [q,ite_eq_right (not_lt.mpr hi),ite_eq_left hi']

/-- In a nontrivial mixing system with cyclic shadowing, every nonempty
open set contains points of every sufficiently large *least* period.
Neither continuity nor compactness is required at this step. -/
theorem Mixing.eventually_minimalPeriod [Nontrivial M] (hm : Mixing f) (hs : CyclicShadowing f)
    {W : Set M} (hW : IsOpen W) (hw : W.Nonempty) :
    ∀ᶠ n : ℕ in atTop, ∃ p ∈ W, minimalPeriod f p = n := by
  obtain ⟨k,⟨a,_,ha⟩,hk⟩ := ((hm.eventually_periodic hs hW hw).and (eventually_gt_atTop 0)).exists
  let s := Set.range fun i : Fin k => f^[i.val] a
  have hs' : IsClosed s := (Set.finite_range _).isClosed
  have hmem (i : ℕ) : f^[i] a ∈ s := ⟨⟨i%k, Nat.mod_lt _ hk⟩,ha.iterate_mod_apply i⟩
  obtain ⟨x,hx,hx'⟩ := exists_nonreturn hm hW hw hk
  have hxs : x ∉ s := by
    rintro ⟨i,rfl⟩
    exact hx' (ha.apply_iterate i.val)
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp (hW.sdiff hs') x ⟨hx,hxs⟩
  let η := ε/3
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨δ,hδ,htrace⟩ := hs.trace_path η hη
  let r := min η (δ/2)
  have hr : 0 < r := lt_min hη (half_pos hδ)
  obtain ⟨L,hL⟩ := excursions hm x hk ha hr
  filter_upwards [eventually_gt_atTop (4*L)] with n hn
  obtain ⟨q,h₀,hend,hstep,hmid⟩ := hL n hn
  have hret : dist (q n) (q 0) < δ := (dist_triangle_right _ _ x).trans_lt
    ((add_lt_add (lt_min_iff.mp hend).2 (lt_min_iff.mp h₀).2).trans_eq (add_halves δ))
  have hn' : 0 < n := by omega
  obtain ⟨p,hp,hnear⟩ := htrace n hn' q hret fun i hi =>
    (lt_min_iff.mp (hstep i hi)).2.trans (half_lt_self hδ)
  have hpx : dist p x < η + η :=
    (dist_triangle p (q 0) x).trans_lt (add_lt_add (hnear 0 hn') (lt_min_iff.mp h₀).1)
  refine ⟨p,(hsub (mem_ball.mpr (hpx.trans (by unfold η; linarith)))).1,
    minimalPeriod_of_avoidance hp hn ?_⟩
  intro i hi hi' heq
  have hpq := hnear i (by omega)
  rw [heq,dist_comm] at hpq
  have hqx : dist (q i) x < ε :=
    (dist_triangle _ p x).trans_lt ((add_lt_add hpq hpx).trans_eq (by unfold η; ring))
  exact (hsub (mem_ball.mpr hqx)).2 (hmid i hi hi' ▸ hmem (i-L))

namespace BlockCharts

variable [CompactSpace M] {S U : Type}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U] (B : BlockCharts g S U)

include B in
theorem dense_periodic_of_transitive (ht : Transitive g) : Dense (periodicPts g) :=
  dense_periodic_of_topologicalAnosov B.topologicalAnosov (openReturns_of_transitive ht)

variable [PreconnectedSpace M]

include B in
theorem mixing_of_transitive (ht : Transitive g) : Mixing g :=
  mixing_of_shadowing_of_open_returns B.topologicalAnosov.2 (openReturns_of_transitive ht)

include B in
theorem eventually_periodic_of_transitive (ht : Transitive g)
    {W : Set M} (hW : IsOpen W) (hw : W.Nonempty) :
    ∀ᶠ n : ℕ in atTop, ∃ p ∈ W, IsPeriodicPt g n p :=
  (B.mixing_of_transitive ht).eventually_periodic
    (cyclicShadowing_of_topologicalAnosov B.topologicalAnosov) hW hw

include B in
theorem eventually_minimalPeriod_of_transitive [Nontrivial M] (ht : Transitive g)
    {W : Set M} (hW : IsOpen W) (hw : W.Nonempty) :
    ∀ᶠ n : ℕ in atTop, ∃ p ∈ W, minimalPeriod g p = n :=
  (B.mixing_of_transitive ht).eventually_minimalPeriod
    (cyclicShadowing_of_topologicalAnosov B.topologicalAnosov) hW hw

end BlockCharts
end OneSided
