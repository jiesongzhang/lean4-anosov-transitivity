module

public import OneSided.Continuation

/-!
# Exclusion of a proper repeller

Choose a single pair of times m,j before choosing the source radius.
After completing all slides, the same inverse iterate sends the entire
open disk into half of a trapping collar. Continuity then handles its
boundary without taking a subsequence of endpoints.
-/

@[expose] public section

open Set Metric Function

namespace OneSided

/-- Finite restart from a uniform positive increment. -/
theorem finite_restart {L δ : ℝ} {P : ℝ → Prop} (hL : 0 ≤ L) (hd : 0 < δ)
    (h0 : P 0) (step : ∀ t ∈ Icc 0 L, P t → ∀ s ∈ Icc t L, s - t ≤ δ → P s) :
    P L := by
  have go : ∀ n : ℕ, P (min ((n : ℝ) * δ) L) := by
    intro n
    induction n with
    | zero => simpa [min_eq_left hL] using h0
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      have hn : 0 ≤ (n : ℝ) * δ := by positivity
      refine step _ ⟨le_min hn hL, min_le_right _ _⟩ ih _
        ⟨min_le_min_right _ (le_add_of_nonneg_right hd.le), min_le_right _ _⟩ ?_
      rcases le_total ((n : ℝ) * δ) L with h | h
      · rw [min_eq_left h, sub_le_iff_le_add']
        exact min_le_left _ _
      · rw [min_eq_right h]
        exact sub_le_iff_le_add.mpr ((min_le_right _ _).trans (le_add_of_nonneg_left hd.le))
  obtain ⟨N, hN⟩ := exists_nat_gt (L / δ)
  simpa only [min_eq_right ((div_lt_iff₀ hd).mp hN).le] using go N

variable {M : Type} [MetricSpace M] {g : M ≃ₜ M} {d : ℕ} {D : ℕ → ℝ}
  {W : Plaques g} {G : Charts d D} {y p : M} {R : ℝ}

namespace Transport

variable {P : Repeller g} (F : Transport P W G y p R)

/-- The pullback time is chosen before r. This quantifier order is what
allows the disk to increase all the way to the first boundary point. -/
theorem complete (hs : Subexp D) {η : ℝ} (hη : 0 < η) :
    ∃ j : ℕ, ∀ r ∈ Ioo 0 R, ∃ h, F.valid r F.L h ∧ F.Short r F.L h j η := by
  obtain ⟨K, _, hK⟩ := F.uniform hs (show (0 : ℝ) < 1 from zero_lt_one)
  let X := max 1 (K * (1 + F.L) ^ (1 : ℝ))
  have hA := zero_lt_one.trans_le G.A_ge
  obtain ⟨_, _, _, ht⟩ := short_track_times F.pos F.lt G.H_ge F.box_pos hη
    (by positivity : 0 < G.A ^ 2)
  obtain ⟨m, j, hm, hj, _⟩ := ht F.L X F.length_nonneg (le_max_left _ _)
  have hθ := F.pos
  have hH := zero_lt_one.trans_le G.H_ge
  refine ⟨j, fun r hr => ?_⟩
  have hsmall (t) (ht' : t ∈ Icc 0 F.L) (h) (hh : F.valid r t h) :
      F.θ ^ m * F.size r t h ≤ F.ξ :=
    (mul_le_mul_of_nonneg_left ((hK r hr t ht' h hh).trans
      (le_max_right _ _)) (pow_nonneg hθ.le m)).trans hm
  have hex : ∃ h, F.valid r F.L h := by
    apply finite_restart (P := fun t => ∃ h, F.valid r t h)
      F.length_nonneg (div_pos F.box_pos (pow_pos hH m)) (F.initial r hr)
    rintro t ht' ⟨h, hh⟩ s hs' hst
    have hfit : ∀ z ∈ closedBall (W.o y) r, F.θ ^ m * dist (h t z) (W.o (F.β t)) ≤ F.ξ :=
      fun _ hz => (mul_le_mul_of_nonneg_left (F.le_size hh ⟨ht'.1, le_rfl⟩ hz)
        (by positivity)).trans (hsmall t ht' h hh)
    obtain ⟨h', hh', _⟩ := F.extend r hr t ht' h hh m hfit s hs'
      ((le_div_iff₀ (pow_pos hH m)).mp hst)
    exact ⟨h', hh'⟩
  obtain ⟨h, hh⟩ := hex
  have hL : F.L ∈ Icc (0 : ℝ) F.L := ⟨F.length_nonneg, le_rfl⟩
  exact ⟨h, hh, F.shorten hr hL hh (hsmall F.L hL h hh) hj⟩

variable [CompactSpace M]

include F in
theorem pullback (hp : p ∈ P.R) (hs : Subexp D) {η : ℝ} (hη : 0 < η) :
    ∃ j : ℕ, ∀ z ∈ ball (W.o y) R, g.symm^[j] (W.incl y z) ∈ thickening η P.R := by
  obtain ⟨j, hj⟩ := F.complete hs hη
  refine ⟨j, fun z hz => ?_⟩
  obtain ⟨r, hr, hr'⟩ := exists_between (mem_ball.mp hz)
  obtain ⟨h, _, hshort⟩ := hj r ⟨dist_nonneg.trans_lt hr, hr'⟩
  have hend := W.stable (F.β F.L) (h F.L z)
  have hmem : F.β F.L ∈ P.R := by rwa [F.finish]
  have hd := hshort F.L ⟨F.length_nonneg, le_rfl⟩ z (mem_closedBall.mpr hr.le)
  exact mem_thickening_iff.mpr ⟨_, P.backward (P.stable hmem hend) j, hd⟩

end Transport

/-- A uniform bound on the pulled-back tracks takes the limiting point
back into the basin. The endpoints themselves need not converge. -/
theorem Edge.exclude [CompactSpace M] {P : Repeller g} {r₀ : ℝ}
    (e : Edge P W y r₀) (hp : p ∈ P.R)
    (F : Transport P W G y p (dist e.z (W.o y))) (hs : Subexp D) : False := by
  obtain ⟨η, hη, hcollar⟩ := P.cushion
  obtain ⟨j, hj⟩ := F.pullback hp hs (half_pos hη)
  let f := fun z => g.symm^[j] (W.incl y z)
  have hc : Continuous f := (g.symm.continuous.iterate j).comp (W.cont y)
  obtain ⟨w, hw, hball⟩ := mem_closure_iff.mp ((W.paths y).radial_closure (W.o y) e.z e.pos)
    (f ⁻¹' ball (f e.z) (η / 2)) (isOpen_ball.preimage hc) (mem_ball_self (half_pos hη))
  obtain ⟨q, hq, hclose⟩ := mem_thickening_iff.mp (hj w hball)
  have hdist : dist (f e.z) (f w) < η / 2 := by rw [dist_comm]; exact hw
  have hnear : dist (f e.z) q < η :=
    (dist_triangle _ (f w) _).trans_lt ((add_lt_add hdist hclose).trans_eq (add_halves η))
  exact e.outside (P.mem_basin.mpr ⟨j, hcollar (mem_thickening_iff.mpr ⟨q, hq, hnear⟩)⟩)

end OneSided
