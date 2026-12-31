module

public import OneSided.VectorModelMetric

/-!
# Properness for ambient groups in arbitrary universes

Cut a broken arc at any prescribed fraction of its length. This gives
compactness of large balls by products, independently of the space in
which unit interval paths are bundled.
-/

@[expose] public section
noncomputable section
namespace OneSided.LogCoordinates.GroupChart
open Set Metric
open scoped Pointwise

variable {G W : Type*} [Group G] [TopologicalSpace G] [NormedAddCommGroup W]
    [NormedSpace ℝ W] (P : GroupChart W G)

theorem stationary (x : G) : Broken P.Exp x x 0 := by
  simpa only [P.zero, norm_zero, mul_one] using Broken.line (Exp := P.Exp) x 0

theorem cut_line (x : G) (v : W) (s : ℝ) (hs : 0 ≤ s) (hv : s ≤ ‖v‖) :
    ∃ z, Broken P.Exp x z s ∧ Broken P.Exp z (x * P.Exp v) (‖v‖ - s) := by
  rcases hs.eq_or_lt with rfl | hs
  · exact ⟨x, P.stationary x, by rw [sub_zero]; exact Broken.line _ _⟩
  have hv' := hs.trans_le hv
  let t := s / ‖v‖
  have ht : t ≤ 1 := (div_le_one hv').mpr hv
  have ht' : 0 < t := div_pos hs hv'
  have he : t * ‖v‖ = s := div_mul_cancel₀ _ hv'.ne'
  refine ⟨x * P.Exp (t • v), ?_, ?_⟩
  · simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos ht', he] using
      Broken.line (Exp := P.Exp) x (t • v)
  · have hu := Broken.line (Exp := P.Exp) (x * P.Exp (t • v)) ((1-t) • v)
    rwa [mul_assoc, ← P.line, add_sub_cancel, one_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ht), sub_mul, one_mul, he] at hu

theorem cut {x y : G} {r : ℝ} (hr : Broken P.Exp x y r)
    (s : ℝ) (hs : 0 ≤ s) (hsr : s ≤ r) :
    ∃ z, Broken P.Exp x z s ∧ Broken P.Exp z y (r-s) := by
  induction hr generalizing s with
  | line x v => exact P.cut_line x v s hs hsr
  | @join x y z a b ha hb ih ik =>
    rcases le_total s a with h|h
    · obtain ⟨u, h₁, h₂⟩ := ih s hs h
      exact ⟨u, h₁, by rw [show a+b-s = a-s+b by ring]; exact h₂.join hb⟩
    · obtain ⟨u, h₁, h₂⟩ := ik (s-a) (sub_nonneg.mpr h) (by linarith)
      exact ⟨u, by simpa only [add_sub_cancel] using ha.join h₁,
        by rw [show a+b-s = b-(s-a) by ring]; exact h₂⟩

variable [FiniteDimensional ℝ W] [ContinuousMul G]

theorem proper_ambient : letI := P.metric; ProperSpace G := by
  let _ := P.metric
  have : IsIsometricSMul G G := P.left_invariant
  obtain ⟨r, hr, hcomp⟩ := P.small_ball
  have grow (s : ℝ) (hs : 0 < s) (hc : IsCompact (closedBall (1 : G) s)) :
      IsCompact (closedBall (1 : G) (3/2*s)) := by
    apply (hc.mul hc).of_isClosed_subset isClosed_closedBall
    intro x hx
    have he : dist 1 x < 2*s := by
      rw [dist_comm]
      linarith only [mem_closedBall.mp hx, hs]
    obtain ⟨t,ht,hts⟩ := exists_lt_of_csInf_lt
      (show {t | Broken P.Exp 1 x t}.Nonempty from ⟨_, one_step P.Exp 1 x⟩) he
    have hn := Broken.nonneg ht
    obtain ⟨u,hu,hv⟩ := P.cut ht (t/2) (by positivity) (by linarith)
    refine Set.mem_mul.mpr ⟨u, ?_, u⁻¹*x, ?_, mul_inv_cancel_left _ _⟩
    · rw [mem_closedBall, dist_comm]
      exact (lengthDist_le _ hu).trans (by linarith)
    · rw [mem_closedBall, ← dist_mul_left u, mul_inv_cancel_left, mul_one, dist_comm]
      exact (lengthDist_le _ hv).trans (by linarith)
  have all (n : ℕ) : IsCompact (closedBall (1 : G) ((3/2)^n*r)) := by
    induction n with
    | zero => simpa using hcomp
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      exact grow _ (by positivity) ih
  constructor
  intro x R
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (R/r) (show (1 : ℝ) < 3/2 by norm_num)
  apply ((all n).image ((continuous_const (y := x)).mul continuous_id)).of_isClosed_subset
    isClosed_closedBall
  intro y hy
  refine ⟨x⁻¹*y, ?_, mul_inv_cancel_left _ _⟩
  rw [mem_closedBall, ← dist_mul_left x, mul_inv_cancel_left, mul_one]
  exact (mem_closedBall.mp hy).trans ((div_lt_iff₀ hr).mp hn).le

end OneSided.LogCoordinates.GroupChart
