module

public import OneSided.HolonomyLimit

/-!
# Continuity of finite transport in moving frames

The identifications used at the earliest points are compared in frames
at a fixed pair of centers. The coherence condition concerns only these
local isometries. No regularity of a holonomy or of a choice of global
trivialization occurs in it.
-/

@[expose] public section
open Function Filter Set Topology
namespace OneSided.Cocycle.StepCharts

variable {M E : Type} [MetricSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : M ≃ₜ M} {C : Cocycle (⇑f) E} (H : C.StepCharts)

/-- Transport an operator at p,q back to the fibers at x,y. -/
def fixed (x y p q : M) (T : E ≃L[ℝ] E) : E ≃L[ℝ] E :=
  ((H.identify x p).toContinuousLinearEquiv.trans T).trans
    (H.identify y q).symm.toContinuousLinearEquiv

@[simp] theorem fixed_center (x y : M) (T : E ≃L[ℝ] E) : H.fixed x y x y T = T := by
  ext v
  simp [fixed,identify]

theorem fixed_norm (x y p q : M) (T : E ≃L[ℝ] E) :
    ‖(H.fixed x y p q T).toContinuousLinearMap‖ = ‖T.toContinuousLinearMap‖ :=
  FiberCocycle.inFrames_norm (H.identify x p).symm (H.identify y q).symm T

theorem fixed_dist (x y p q : M) (T V : E ≃L[ℝ] E) :
    dist (H.fixed x y p q T).toContinuousLinearMap (H.fixed x y p q V).toContinuousLinearMap =
      dist T.toContinuousLinearMap V.toContinuousLinearMap := by
  rw [dist_eq_norm,dist_eq_norm]
  have he : (H.fixed x y p q T).toContinuousLinearMap -
      (H.fixed x y p q V).toContinuousLinearMap =
      ((H.identify y q).symm : E →L[ℝ] E).comp
        ((T.toContinuousLinearMap - V.toContinuousLinearMap).comp
          (H.identify x p : E →L[ℝ] E)) := by
    ext v
    simp [fixed]
  rw [he,ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]

/-- Coherence under changes of the two frame centers, only on nearby
pairs. In a fixed trivialization this is continuity of a pair of frames. -/
def Coherent : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∀ x y, dist x y < ρ → ContinuousAt
    (fun p : M × M => (H.fixed x y p.1 p.2 (H.identify p.1 p.2).toContinuousLinearEquiv
      ).toContinuousLinearMap) (x,y)

theorem fixed_product (N n : ℕ) (x : M) :
    ContinuousAt (fun p => (H.fixed x ((power f N)^[n] x) p ((power f N)^[n] p)
      (C.block N n p)).toContinuousLinearMap) x := by
  have h := H.regular.product f.continuous (N*n) x
  let R : E →L[ℝ] E := (H.J ((power f N)^[n] x) ((power f N)^[n] x)).symm
  let L : E →L[ℝ] E := H.J x x
  have hu := (continuousAt_const (y := R)).clm_comp (h.clm_comp
    (continuousAt_const (y := L)))
  simp only [FiberCocycle.localProduct,framed_segment,iterate_mul] at hu
  exact hu

theorem fixed_back (N n : ℕ) (x : M) :
    ContinuousAt (fun p => (H.fixed ((power f N).symm^[n] x) x ((power f N).symm^[n] p) p
      (C.block N n ((power f N).symm^[n] p))).toContinuousLinearMap) x := by
  let g := power f N
  have e := (show LeftInverse (⇑g) (⇑g.symm) from g.right_inv).iterate n
  have h := (H.fixed_product N n (g.symm^[n] x)).comp'
    (x := x) (g.symm.continuous.iterate n).continuousAt
  simpa only [g,show ∀ z, (power f N)^[n] ((power f N).symm^[n] z) = z from e] using h

theorem fixed_comp (x y a b p q u v : M) (X Y : E ≃L[ℝ] E) :
    H.fixed x y p q ((X.symm.trans (H.identify u v).toContinuousLinearEquiv).trans Y) =
      (((H.fixed a x u p X).symm.trans
        (H.fixed a b u v (H.identify u v).toContinuousLinearEquiv)).trans
          (H.fixed b y v q Y)) := by
  ext w
  simp [fixed]

variable [FiniteDimensional ℝ E]

theorem fixed_approx (hc : H.Coherent) (N : ℕ) (U : PathAtlas (power f N).symm)
    {δ : ℝ} {x y : M} (hxy : Reach (power f N).symm U.θ δ x y) :
    ∀ᶠ n : ℕ in atTop, ContinuousAt
      (fun p : M × M => (H.fixed x y p.1 p.2 (H.approx N p.1 p.2 n)).toContinuousLinearMap)
      (x,y) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨ρ,hρ,hr⟩ := hc
  have hs := (tendsto_pow_atTop_nhds_zero_of_lt_one U.nonneg U.lt).mul_const δ
  rw [zero_mul] at hs
  filter_upwards [hs.eventually_lt_const hρ] with n hn
  let g := power f N
  let a := g.symm^[n] x
  let b := g.symm^[n] y
  have hi := (hr a b ((hxy.estimate n).trans_lt hn)).comp' (x := (x,y))
    (((g.symm.continuous.iterate n).comp continuous_fst).prodMk
      ((g.symm.continuous.iterate n).comp continuous_snd)).continuousAt
  have hx := (FiberCocycle.continuousAt_symm_of_forward (H.fixed_back N n x)).comp'
    (x := (x,y)) continuous_fst.continuousAt
  have hy := (H.fixed_back N n y).comp' (x := (x,y)) continuous_snd.continuousAt
  refine (hy.clm_comp (hi.clm_comp hx)).congr_of_eventuallyEq (Eventually.of_forall ?_)
  intro p
  dsimp only [approx,comp_apply]
  rw [H.fixed_comp (a := a) (b := b)]
  rfl


/-- A uniform tail with an absolute coefficient of one is enough. -/
def UniformTail (N : ℕ) (U : PathAtlas (power f N).symm) (δ : ℝ) : Prop :=
  ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ x y,
    Reach (power f N).symm U.θ δ x y → ∃ T : E ≃L[ℝ] E,
      Tendsto (fun n => (H.approx N x y n).toContinuousLinearMap)
        atTop (𝓝 T.toContinuousLinearMap) ∧
      (∀ n : ℕ, dist (H.approx N x y n).toContinuousLinearMap
        T.toContinuousLinearMap ≤ q ^ n) ∧ ‖T.toContinuousLinearMap‖ ≤ 2

variable {H} {N : ℕ} {U : PathAtlas (power f N).symm} {δ : ℝ}

theorem UniformTail.near (ht : H.UniformTail N U δ) (hc : H.Coherent)
    {x y : M} {T : E ≃L[ℝ] E} (hxy : Reach (power f N).symm U.θ δ x y)
    (hT : Tendsto (fun n => (H.approx N x y n).toContinuousLinearMap)
      atTop (𝓝 T.toContinuousLinearMap)) {ε : ℝ} (he : 0 < ε) :
    ∃ k : ℕ, ∀ᶠ p : M × M in 𝓝 (x,y), Reach (power f N).symm U.θ δ p.1 p.2 →
      ∀ n ≥ k, dist (H.fixed x y p.1 p.2 (H.approx N p.1 p.2 n)).toContinuousLinearMap
        T.toContinuousLinearMap ≤ ε := by
  obtain ⟨q,hq,hq',hu⟩ := ht
  have hp : 0 < ε/4 := by positivity
  obtain ⟨k,hk,hk',hd⟩ := ((H.fixed_approx hc N U hxy).and
    (((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').eventually_lt_const hp).and
      (hT.eventually (Metric.ball_mem_nhds _ hp)))).exists
  refine ⟨k,?_⟩
  have hd' := Metric.mem_ball.mp hd
  filter_upwards [hk.tendsto.eventually (Metric.ball_mem_nhds _ hp)] with p hp'
  intro h n hn
  obtain ⟨V,_,hv,_⟩ := hu _ _ h
  have h₁ := (dist_triangle_right (H.approx N p.1 p.2 n).toContinuousLinearMap
    (H.approx N p.1 p.2 k).toContinuousLinearMap V.toContinuousLinearMap).trans
      (add_le_add ((hv n).trans (pow_le_pow_of_le_one hq hq'.le hn)) (hv k))
  have h₂ := Metric.mem_ball.mp hp'
  rw [H.fixed_center] at h₂
  apply (dist_triangle _
    (H.fixed x y p.1 p.2 (H.approx N p.1 p.2 k)).toContinuousLinearMap _).trans
  rw [H.fixed_dist]
  exact (add_le_add h₁ ((dist_triangle _ _ _).trans (add_le_add h₂.le hd'.le))).trans
    (by linarith only [hk'])

end OneSided.Cocycle.StepCharts
