module

public import OneSided.SpectrumBridgeEnergy
public import OneSided.SpectrumBridgeMeans

/-!
# The cutoff on the model group

The conjugacy maps the fixed point of the lifted dynamics to the
identity. We use the arbitrary prefactor in the original exponential
contraction estimate, keeping the original time scale throughout.
-/

@[expose] public section
open Metric Set MeasureTheory Filter Function Topology
open scoped ENNReal

namespace OneSided.SpectrumBridge.LiftedLeaf

variable {M E W : Type} [MetricSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [MetricSpace W] [MeasurableSpace W] {f : M → M}
  {C : Cocycle f E} (H : LiftedLeaf C W)
  {S : Type*} [Group S] [MetricSpace S]
  (P : W ≃ₜ S) {L : S ≃* S} (conj : Semiconj P H.F L)

theorem decay (r : ℝ) : Tendsto (fun n : ℕ => H.B * H.θ^n * r) atTop (𝓝 0) := by
  simpa only [mul_zero,zero_mul] using
    ((tendsto_pow_atTop_nhds_zero_of_lt_one H.nonneg H.lt).const_mul H.B).mul_const r

include conj in
theorem center (n : ℕ) (v : S) : H.F^[n] (P.symm v) = P.symm (L^[n] v) := by
  apply P.injective
  rw [conj.iterate_right n,P.apply_symm_apply,P.apply_symm_apply]

include conj in
theorem contraction (v : S) : Tendsto (fun n : ℕ => L^[n] v) atTop (𝓝 1) := by
  have hfix (n : ℕ) : H.F^[n] (P.symm 1) = P.symm 1 := by
    rw [H.center P conj]
    exact congrArg P.symm ((show IsFixedPt (⇑L) 1 from map_one L).iterate n)
  have h : Tendsto (fun n : ℕ => H.F^[n] (P.symm v)) atTop (𝓝 (P.symm 1)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (H.decay (dist (P.symm v) (P.symm 1))) (fun _ => dist_nonneg) (fun n => ?_)
    have hb := H.contract n (P.symm v) (P.symm 1)
    rwa [hfix] at hb
  have hc := (P.continuous.tendsto (P.symm 1)).comp h
  simpa only [Function.comp_def,H.center P conj,P.apply_symm_apply] using hc

variable [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    [ProperSpace W] [BorelSpace W] (vol : Measure E) [vol.IsAddHaarMeasure] {d : ℕ}
    (frame : (Fin d → ℝ) ≃L[ℝ] E) (hd : Module.finrank ℝ E = d)

omit [Nontrivial E] in
/-- Averaging the actual pulled-back cutoff is the same as averaging
the transported maximum supplied by the disk theorem. -/
theorem average_eq (n : ℕ) :
    modelAverage P H.F (H.phi (P.symm 1)) (H.frames.volume vol) H.ρ n =
      avg P (H.frames.volume vol) H.ρ (H.disk vol frame hd (P.symm 1) n).cutoff := by
  funext v
  unfold modelAverage avg
  simp_rw [H.disk_cutoff vol frame hd]

include conj in
/-- Both radii are fixed before any iterate or translation is chosen. -/
theorem support (hP : Coarse P) :
    ∃ r R : ℝ, 0 < r ∧ r < R ∧ ∀ᶠ n : ℕ in atTop,
      (∀ v, L^[n] v ∈ ball 1 r →
        modelAverage P H.F (H.phi (P.symm 1)) (H.frames.volume vol) H.ρ n v = 1) ∧
      (∀ v, modelAverage P H.F (H.phi (P.symm 1)) (H.frames.volume vol) H.ρ n v ≠ 0 →
        L^[n] v ∈ ball 1 R) := by
  let o := P.symm 1
  let ν := H.frames.volume vol
  let J := H.frames.normalized vol
  have hr := H.frames.radius
  have hs : H.ρ ≤ 2 * H.ρ := by linarith
  have hvol := J.volume_charts (d := Module.finrank ℝ E) rfl
  obtain ⟨r,hr',hin⟩ := Metric.continuousAt_iff.mp
    (P.symm.continuous.continuousAt (x := 1)) (H.ρ/4) (by positivity)
  obtain ⟨R,_,hout⟩ := hP (2*H.ρ)
  refine ⟨r,max r R + 1,hr',(le_max_left _ _).trans_lt (lt_add_one _),?_⟩
  filter_upwards [(H.decay H.ρ).eventually_lt_const (by positivity : 0 < H.ρ/4)] with n hn
  have hnear (v : S) (x : W) (hx : x ∈ ball (P.symm v) H.ρ) :
      dist (H.F^[n] x) (P.symm (L^[n] v)) < H.ρ/4 := by
    rw [← H.center P conj]
    exact ((H.contract n _ _).trans (mul_le_mul_of_nonneg_left (mem_ball.mp hx).le
      (mul_nonneg H.bound (pow_nonneg H.nonneg n)))).trans_lt hn
  have mean (v : S) (a : ℝ) (ha : ∀ x ∈ ball (P.symm v) H.ρ, H.phi o (H.F^[n] x) = a) :
      modelAverage P H.F (H.phi o) ν H.ρ n v = a :=
    (setAverage_congr_fun measurableSet_ball (.of_forall ha)).trans
      (setAverage_const (hvol.pos _ hr (by linarith)) (hvol.finite _ hr (by linarith)) a)
  constructor
  · intro v hv
    apply mean v 1
    intro x hx
    have hb : H.F^[n] x ∈ closedBall o (H.ρ/2) := by
      apply mem_closedBall.mpr
      apply (dist_triangle _ (P.symm (L^[n] v)) _).trans
      have ht : dist (P.symm (L^[n] v)) o < H.ρ/4 := hin (mem_ball.mp hv)
      linarith only [hnear v x hx,ht]
    rw [phi,(J.radial o hr hs).plateau _ hb,max_eq_right zero_le_one]
  · intro v hv
    by_contra h
    apply hv
    apply mean v 0
    intro x hx
    have hb : 61/62 * H.ρ ≤ dist (H.F^[n] x) o := by
      by_contra! hbad
      apply h
      have hw : dist (P.symm (L^[n] v)) o ≤ 2*H.ρ := by
        apply (dist_triangle _ (H.F^[n] x) _).trans
        rw [dist_comm _ (H.F^[n] x)]
        linarith only [hnear v x hx,hbad,hr]
      have hR := hout _ _ hw
      unfold o at hR
      rw [P.apply_symm_apply,P.apply_symm_apply] at hR
      exact mem_ball.mpr ((hR.trans_le (le_max_right r R)).trans (lt_add_one _))
    rw [phi,(J.radial o hr hs).vanishes _ hb,max_self]

end OneSided.SpectrumBridge.LiftedLeaf
