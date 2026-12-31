module

public import OneSided.ProductCoverAxes
public import OneSided.CoarseDynamics

/-!
# Bounded orbits on the universal cover

The bracket commutes with every lift of the adapted iterate. Comparing
the wrong leg at arbitrarily late times rules out any nonzero displacement
in that coordinate for a bounded half-orbit. A finite collection of lifts
has a common large-scale distance bound, allowing passage back to the
original time scale.
-/

@[expose] public section

open Function Filter Set Metric Topology
open scoped unitInterval
namespace OneSided.ProductCover.Total

variable {M : Type} [MetricSpace M] [CompactSpace M] {g : M ≃ₜ M}
  {A : PathAtlas g} {U : PathAtlas g.symm} {h : Continuation A U}
  {hs : Dynamics.HasTwoSidedShadowing g} {x : M} {r : ℝ}

/-- The same coarse estimate works for all lifts in a finite family. -/
theorem finite_lifts {ι : Type} [Fintype ι] (hr : 0 < r) (Q : Quantitative A U r)
    (f : ι → M → M) (hf : ∀ i, Continuous (f i))
    (F : ι → Total h hs x → Total h hs x) (hc : ∀ i, Continuous (F i))
    (hp : ∀ i, Semiconj proj (F i) (f i)) (R : ℝ) :
    ∃ K : ℝ, ∀ i e w, dist e w ≤ R → dist (F i e) (F i w) ≤ K := by
  obtain ⟨B,-⟩ := LocalRectangle.exists_small A U hs zero_lt_one
  obtain ⟨D,hD⟩ := LocalRectangle.exists_small A U hs B.step_pos
  let a (y) := fun i => f i y
  have ha : Continuous a := continuous_pi hf
  obtain ⟨δ,hδ,hsmall⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous ha) D.ε D.pos
  refine ⟨(1 + R / (δ/2)) * (D.r + D.r),?_⟩
  intro i e w he
  obtain ⟨γ,hγ,h₀,h₁,hstep⟩ := segments h hs hr Q x e w
  have speed (s t : I) : dist (γ s) (γ t) ≤ dist e w * dist s t := by
    rw [Subtype.dist_eq,Real.dist_eq]
    rcases le_total s t with hst | hst
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (show (s : ℝ) ≤ t from hst))]
      exact hstep _ _ hst
    · rw [dist_comm (γ s),abs_of_nonneg (sub_nonneg.mpr (show (t : ℝ) ≤ s from hst))]
      exact hstep _ _ hst
  let η := (coords h hs x) ∘ F i ∘ γ
  have hη := (coords h hs x).continuous.comp ((hc i).comp hγ)
  have localBound (s t : I) (ht : R * dist s t ≤ δ/2) :
      h.ds (η s) (η t) ≤ D.r ∧ h.du (η s) (η t) ≤ D.r := by
    apply h.local_legs B D hD.le hη
    intro u hu
    change dist (F i (γ u)).proj (F i (γ s)).proj < _
    rw [hp i,hp i]
    apply (dist_pi_lt_iff D.pos).mp _ i
    apply hsmall
    exact ((γ u).projected _).trans_lt ((speed _ _).trans_lt
      ((mul_le_mul he (subarc hu) dist_nonneg (dist_nonneg.trans he)).trans_lt
        (ht.trans_lt (half_lt_self hδ))))
  rw [← h₀,← h₁]
  apply subdivide (dist_nonneg.trans he) (half_pos hδ) (add_nonneg D.r_pos.le D.r_pos.le)
    (F i ∘ γ) _ 0 1
  intro s t ht
  have ht' : R * dist t s ≤ δ/2 := by rwa [dist_comm]
  exact (h.bracket_cost B (η s) (η t)).upper.trans
    (add_le_add (localBound s t ht).2 (localBound t s ht').1)

variable [PreconnectedSpace M] {G : Total h hs x ≃ₜ Total h hs x}

theorem map_meet (hG : Semiconj proj G g) (e w : Total h hs x) :
    G (e.meet w) = (G e).meet (G w) := by
  have hc : IsCoveringMap (proj : Total h hs x → M) :=
    (h.covering hs x).2.comp_homeomorph (coords h hs x)
  have stable := (LeafSection.invariant stableSection hc G hG w (e.meet w)).mpr rfl
  have unstable := (LeafSection.invariant unstableSection hc G.symm (inverse_semiconj hG)
    (G e) (G (e.meet w))).mp (by rw [G.symm_apply_apply,G.symm_apply_apply]; rfl)
  exact congrArg mk (Prod.ext unstable stable)

theorem contracts (hG : Semiconj proj G g) (n : ℕ) (e w : Total h hs x) :
    (G^[n] e).ds (G^[n] w) ≤ A.θ^n * e.ds w ∧
    (G.symm^[n] e).du (G.symm^[n] w) ≤ U.θ^n * e.du w := by
  have h₁ (a b : Total h hs x) : G^[n] (a.meet b) = (G^[n] a).meet (G^[n] b) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply',iterate_succ_apply',iterate_succ_apply',ih,map_meet hG]
  have h₂ (a b : Total h hs x) : G.symm^[n] (a.meet b) =
      (G.symm^[n] a).meet (G.symm^[n] b) := by
    apply G.injective.iterate n
    rw [h₁ (G.symm^[n] a), (show LeftInverse (⇑G) (⇑G.symm) from G.right_inv).iterate n,
      (show LeftInverse (⇑G) (⇑G.symm) from G.right_inv).iterate n,
      (show LeftInverse (⇑G) (⇑G.symm) from G.right_inv).iterate n]
  constructor
  · change A.leafDist (G^[n] e).proj (((G^[n] w).meet (G^[n] e)).proj) ≤ _
    rw [← h₁,hG.iterate_right n _,hG.iterate_right n _]
    exact (A.iterate_dist_bound le_rfl (A.asymptotic
      ((h.horizontal e.plane.2 e.plane.1).reach_dist (h.horizontal e.plane.2 w.plane.1))) n).2
  · obtain ⟨B,-⟩ := LocalRectangle.exists_small A U hs zero_lt_one
    change U.leafDist (G.symm^[n] e).proj (((G.symm^[n] e).meet (G.symm^[n] w)).proj) ≤ _
    rw [← h₂,(inverse_semiconj hG).iterate_right n _,(inverse_semiconj hG).iterate_right n _]
    exact (U.iterate_dist_bound le_rfl (U.asymptotic
      ((h.upright B e.plane.1 e.plane.2).reach_dist (h.upright B e.plane.1 w.plane.2))) n).2

omit [PreconnectedSpace M] in
theorem leg_bound (hr : 0 < r) (Q : Quantitative A U r) (R : ℝ) :
    ∃ K : ℝ, ∀ e w : Total h hs x, dist e w ≤ R → e.du w ≤ K ∧ e.ds w ≤ K := by
  obtain ⟨C,q,hC,hq,H⟩ := h.polynomial_length hs hr Q
  have step (e w : Total h hs x) (hd : dist e w ≤ R) :
      e.du w + w.ds e ≤ C * (1+R)^q :=
    (H e.plane w.plane).2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity : 0 ≤ 1 + dist e w) (add_le_add le_rfl hd) hq.le) hC.le)
  exact ⟨_,fun e w he => ⟨(le_add_of_nonneg_right (w.ds_nonneg e)).trans (step e w he),
    (le_add_of_nonneg_left (w.du_nonneg e)).trans (step w e ((dist_comm _ _).trans_le he))⟩⟩

theorem bounded_forward (hr : 0 < r) (Q : Quantitative A U r)
    (hG : Semiconj proj G g) (w e : Total h hs x) :
    (∃ C : ℝ, ∀ n : ℕ, dist (G^[n] w) (G^[n] e) ≤ C) ↔ w ∈ e.stable := by
  constructor
  · rintro ⟨C,H⟩
    obtain ⟨K,hK⟩ := leg_bound (h := h) (hs := hs) (x := x) hr Q C
    have hd : w.du e ≤ 0 := by
      have ht : Tendsto (fun n : ℕ => U.θ^n * K) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one U.nonneg U.lt).mul_const K
      apply ge_of_tendsto' ht
      intro n
      have hh := (contracts hG n (G^[n] w) (G^[n] e)).2
      have hi := (show LeftInverse (⇑G.symm) (⇑G) from G.left_inv).iterate n
      rw [hi,hi] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left (hK _ _ (H n)).1 (pow_nonneg U.nonneg _))
    obtain ⟨B,-⟩ := LocalRectangle.exists_small A U hs zero_lt_one
    rw [du,h.du_eq B] at hd
    exact (h.upright B w.plane.1).injective (dist_le_zero.mp hd)
  · intro he
    have eq (n : ℕ) : (G^[n] e).meet (G^[n] w) = G^[n] e := by
      induction n with
      | zero =>
        exact congrArg mk (Prod.ext rfl (show w.plane.2 = e.plane.2 from he))
      | succ n ih =>
        rw [iterate_succ_apply',iterate_succ_apply',← map_meet hG,ih]
    refine ⟨w.ds e,fun n => ?_⟩
    have hh := (G^[n] w).stable_dist_le (G^[n] e)
    rw [eq] at hh
    exact hh.trans ((contracts hG n w e).1.trans
      (mul_le_of_le_one_left (w.ds_nonneg e) (pow_le_one₀ A.nonneg A.lt.le)))

theorem bounded_backward (hr : 0 < r) (Q : Quantitative A U r)
    (hG : Semiconj proj G g) (w e : Total h hs x) :
    (∃ C : ℝ, ∀ n : ℕ, dist (G.symm^[n] w) (G.symm^[n] e) ≤ C) ↔ w ∈ e.unstable := by
  constructor
  · rintro ⟨C,H⟩
    obtain ⟨K,hK⟩ := leg_bound (h := h) (hs := hs) (x := x) hr Q C
    have hd : w.ds e ≤ 0 := by
      have ht : Tendsto (fun n : ℕ => A.θ^n * K) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one A.nonneg A.lt).mul_const K
      apply ge_of_tendsto' ht
      intro n
      have hh := (contracts hG n (G.symm^[n] w) (G.symm^[n] e)).1
      have hi := (show LeftInverse (⇑G) (⇑G.symm) from G.right_inv).iterate n
      rw [hi,hi] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left (hK _ _ (H n)).2 (pow_nonneg A.nonneg _))
    exact (h.horizontal w.plane.2).injective (dist_le_zero.mp hd)
  · intro he
    have eq (n : ℕ) : (G.symm^[n] w).meet (G.symm^[n] e) = G.symm^[n] e := by
      induction n with
      | zero =>
        exact congrArg mk (Prod.ext (show w.plane.1 = e.plane.1 from he) rfl)
      | succ n ih =>
        rw [iterate_succ_apply',iterate_succ_apply']
        apply G.injective
        rw [map_meet hG,G.apply_symm_apply,G.apply_symm_apply,ih]
    refine ⟨w.du e,fun n => ?_⟩
    have hh := (G.symm^[n] w).unstable_dist_le (G.symm^[n] e)
    rw [eq] at hh
    exact hh.trans ((contracts hG n w e).2.trans
      (mul_le_of_le_one_left (w.du_nonneg e) (pow_le_one₀ U.nonneg U.lt.le)))

omit [PreconnectedSpace M] in
theorem bounded_power_iff (hr : 0 < r) (Q : Quantitative A U r)
    {N : ℕ} (hN : 0 < N) {f : M ≃ₜ M} {F : Total h hs x ≃ₜ Total h hs x}
    (hf : Semiconj proj F f) (w e : Total h hs x) :
    (∃ C : ℝ, ∀ n : ℕ, dist (F^[n] w) (F^[n] e) ≤ C) ↔
      (∃ C : ℝ, ∀ n : ℕ, dist ((F^[N])^[n] w) ((F^[N])^[n] e) ≤ C) := by
  simp only [← iterate_mul]
  constructor
  · exact fun ⟨C,H⟩ => ⟨C,fun _ => H _⟩
  rintro ⟨R,H⟩
  obtain ⟨K,hK⟩ := finite_lifts hr Q (fun i : Fin N => f^[i.val])
    (fun i => f.continuous.iterate i.val) (fun i => F^[i.val]) (fun i => F.continuous.iterate i.val)
    (fun i => hf.iterate_right i.val) R
  refine ⟨K,fun n => ?_⟩
  simpa only [← iterate_add_apply,Nat.mod_add_div] using
    hK ⟨n % N,Nat.mod_lt _ hN⟩ _ _ (H (n/N))

/-- Unique global bracket picked out by bounded half-orbits of a lift
of the original map, even though all contractions use a positive power. -/
theorem bounded_product (hr : 0 < r) (Q : Quantitative A U r)
    {N : ℕ} (hN : 0 < N) {f : M ≃ₜ M} (hg : power f N = g)
    {F : Total h hs x ≃ₜ Total h hs x} (hf : Semiconj proj F f) :
    BoundedProduct F := by
  have hh : Semiconj proj (power F N) g := hg ▸ hf.iterate_right N
  intro y z
  have hs' (w : Total h hs x) := (bounded_power_iff hr Q hN hf w y).trans
    (bounded_forward hr Q hh w y)
  have hu' (w : Total h hs x) := (bounded_power_iff hr Q hN (inverse_semiconj hf) w z).trans
    (bounded_backward hr Q hh w z)
  refine ⟨z.meet y,⟨(hs' _).mpr rfl,(hu' _).mpr rfl⟩,?_⟩
  intro w hw
  exact congrArg mk (Prod.ext ((hu' w).mp hw.2) ((hs' w).mp hw.1))

end OneSided.ProductCover.Total
