module

public import OneSided.HolonomyLimit

/-!
# Stopping two stable chords and propagating their errors

The stopping time is the last iterate before either chord exceeds a
shrinking radius. Both lengths are small all the way to this time.
One has a quantitative lower bound at the stopping time. The radius
decays more slowly than the unstable separation of the two chords.
-/

@[expose] public section
open Function Filter Set Topology

namespace OneSided

variable {M E : Type} [MetricSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : M ≃ₜ M} {N : ℕ} {C : Cocycle (⇑f) E}
  {x y z w : M} {b ρ r : ℝ}

/-- A stable chord stays on one local sheet up to the given inverse time. -/
def ChordChain (g : M ≃ₜ M) (ρ b r : ℝ) (x z : M) (n : ℕ) : Prop :=
  ∀ i ≤ n, g.symm^[i] z ∈ orbitCore g ρ (g.symm^[i] x) ∧
    dist (g.symm^[i] x) (g.symm^[i] z) ≤ b ^ i * r

theorem chord_chain (hx : z ∈ orbitCore g ρ x) (hb : 0 ≤ b) (hb' : b < 1)
    (hr : 0 < r) (hρ : r ≤ ρ) {n : ℕ}
    (h : ∀ i ≤ n, dist (g.symm^[i] x) (g.symm^[i] z) ≤ b ^ i * r) :
    ChordChain g ρ b r x z n := by
  intro i hi
  refine ⟨?_,h i hi⟩
  induction i with
  | zero => exact hx
  | succ i ih =>
    intro j
    cases j with
    | zero =>
      rw [iterate_zero_apply,iterate_zero_apply,dist_comm]
      exact (h _ hi).trans ((mul_le_of_le_one_left hr.le (pow_le_one₀ hb hb'.le)).trans hρ)
    | succ j =>
      rw [iterate_succ_apply g,iterate_succ_apply g,iterate_succ_apply' g.symm,
        iterate_succ_apply' g.symm,g.apply_symm_apply,g.apply_symm_apply]
      exact ih (Nat.le_of_succ_le hi) j

private theorem chord_nontrivial (A : PathAtlas g) (hx : z ∈ orbitCore g ρ x)
    (ha : ρ ≤ A.γ) (hb : 0 ≤ b) (hb' : b < 1) (hr : 0 < r) (hρ : r ≤ ρ)
    (hxz : x ≠ z) :
    ∃ i : ℕ, b^i * r < dist (g.symm^[i] x) (g.symm^[i] z) := by
  by_contra! h
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hb hb').mul_const r
  rw [zero_mul] at ht
  obtain ⟨i,hi⟩ := (ht.eventually_lt_const (dist_pos.mpr hxz)).exists
  have hmem := (chord_chain hx hb hb' hr hρ (fun j (_ : j ≤ i) => h j) i le_rfl).1
  have hu := A.contract _ _ _ (A.core_center (g.symm^[i] x)) (fun n => (hmem n).trans ha) i
  have e := (show LeftInverse (⇑g) (⇑g.symm) from g.right_inv).iterate i
  rw [e,e] at hu
  exact hi.not_ge (hu.trans ((mul_le_of_le_one_left dist_nonneg
    (pow_le_one₀ A.nonneg A.lt.le)).trans (h i)))

/-- The estimate for the stopping scale uses the ambient inverse
Lipschitz constant of the chosen power. -/
theorem stop_chords (A : PathAtlas g) (hx : z ∈ orbitCore g ρ x)
    (hy : w ∈ orbitCore g ρ y) (ha : ρ ≤ A.γ) (hb : 0 ≤ b) (hb' : b < 1)
    (hr : 0 < r) (hρ : r ≤ ρ) (hxz : x ≠ z) {k : ℕ}
    (h : ∀ i ≤ k, max (dist (g.symm^[i] x) (g.symm^[i] z))
      (dist (g.symm^[i] y) (g.symm^[i] w)) ≤ b ^ i * r) :
    ∃ n ≥ k, ChordChain g ρ b r x z n ∧ ChordChain g ρ b r y w n ∧
      b ^ n * (b*r/A.H) ≤ max (dist (g.symm^[n] x) (g.symm^[n] z))
        (dist (g.symm^[n] y) (g.symm^[n] w)) := by
  classical
  let d (i : ℕ) := max (dist (g.symm^[i] x) (g.symm^[i] z))
    (dist (g.symm^[i] y) (g.symm^[i] w))
  have he : ∃ i : ℕ, b ^ i * r < d i := by
    obtain ⟨i,hi⟩ := chord_nontrivial A hx ha hb hb' hr hρ hxz
    exact ⟨i,hi.trans_le (le_max_left _ _)⟩
  have hl := Nat.find_spec he
  have hk : k < Nat.find he := lt_of_not_ge (fun hh => hl.not_ge (h _ hh))
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hk)
  have hu (i : ℕ) (hi : i ≤ n) : d i ≤ b ^ i * r :=
    le_of_not_gt (Nat.find_min he (hn ▸ Nat.lt_succ_of_le hi))
  refine ⟨n,by omega,chord_chain hx hb hb' hr hρ (fun i hi => (max_le_iff.mp (hu i hi)).1),
    chord_chain hy hb hb' hr hρ (fun i hi => (max_le_iff.mp (hu i hi)).2),?_⟩
  rw [hn] at hl
  have hp := zero_lt_one.trans_le A.H_ge
  have hd : d (n+1) ≤ A.H * d n := by
    unfold d
    simp only [iterate_succ_apply' (⇑g.symm)]
    rw [mul_max_of_nonneg _ _ hp.le]
    exact max_le_max (A.inverse _ _) (A.inverse _ _)
  rw [← mul_div_assoc,div_le_iff₀ hp,mul_comm _ A.H,← mul_assoc,← pow_succ]
  exact hl.le.trans hd

namespace Cocycle.StepCharts

variable (H : C.StepCharts) (A : PathAtlas (power f N))

/-- Local estimates on stable chords centered at one of their endpoints.
The quantities involve only coordinates, changes of frame and one
application of the dynamics. The comparison of chords uses ambient
displacements of their endpoints, without any holonomy assumption. -/
structure Chords where
  v : M → M → E
  ρ : ℝ
  α : ℝ
  K : ℝ
  pos : 0 < ρ
  small : ρ ≤ A.γ
  positive : 0 < α
  bound : 1 ≤ K
  lower : ∀ x z, z ∈ orbitCore (power f N) ρ x → dist x z ≤ K * ‖v x z‖
  error : ∀ x z, z ∈ orbitCore (power f N) ρ x →
    dist (v (power f N x) (power f N z)) (C.block N 1 x (v x z)) ≤
      K * dist x z ^ α * ‖v (power f N x) (power f N z)‖
  compare : ∀ x z y w, z ∈ orbitCore (power f N) ρ x →
    w ∈ orbitCore (power f N) ρ y → dist x y < ρ → dist z w < ρ →
    dist (v y w) (H.identify x y (v x z)) ≤ K * (dist x y + dist z w) ^ α

namespace Chords

variable {A H} (V : H.Chords A)

/-- Recenter a chord in a fixed chart. This additional regularity
is only needed for strict two-point estimates. -/
def Recenter : Prop :=
  ∀ x, ∀ ε : ℝ, 0 < ε → ∀ᶠ p : M × M in 𝓝 (x,x),
    p.2 ∈ orbitCore (power f N) V.ρ p.1 →
    dist (V.v p.1 p.2) (H.identify x p.1 (V.v x p.2 - V.v x p.1)) ≤
      ε * ‖V.v x p.2 - V.v x p.1‖

/-- Linear transport to the present of a chord at inverse time n. -/
def push (x z : M) (n : ℕ) :=
  C.block N n ((power f N).symm^[n] x)
    (V.v ((power f N).symm^[n] x) ((power f N).symm^[n] z))

@[simp] theorem push_zero (x z : M) : V.push x z 0 = V.v x z := by
  simp only [push,block,Nat.mul_zero,segment]; rfl

theorem push_step (x z : M) (i : ℕ)
    (hs : (power f N).symm^[i+1] z ∈ orbitCore (power f N) V.ρ
      ((power f N).symm^[i+1] x)) :
    dist (V.push x z i) (V.push x z (i+1)) ≤ ‖V.push x z i‖ *
      (distortion (C.block N i ((power f N).symm^[i] x)) * V.K *
        dist ((power f N).symm^[i+1] x) ((power f N).symm^[i+1] z) ^ V.α) := by
  let g := power f N
  let X := C.block N i (g.symm^[i] x)
  let u := V.v (g.symm^[i] x) (g.symm^[i] z)
  have e (p : M) : power f N ((power f N).symm^[i+1] p) = (power f N).symm^[i] p := by
    rw [iterate_succ_apply',(power f N).apply_symm_apply]
  have he := V.error _ _ hs
  rw [e,e,dist_eq_norm] at he
  have hu : ‖u‖ ≤ ‖X.symm.toContinuousLinearMap‖ * ‖X u‖ := by
    simpa only [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply] using
      X.symm.toContinuousLinearMap.le_opNorm (X u)
  rw [push,push,block_back,ContinuousLinearEquiv.trans_apply,dist_eq_norm,← map_sub]
  apply (X.toContinuousLinearMap.le_opNorm _).trans
  have hk := zero_lt_one.trans_le V.bound
  exact (mul_le_mul_of_nonneg_left (he.trans
    (mul_le_mul_of_nonneg_left hu (by positivity))) (norm_nonneg _)).trans_eq
      (by unfold distortion; dsimp only [X,u,g]; ring)

variable [CompactSpace M]

/-- At the shrinking stopping scale, all accumulated nonlinear errors
are small relative to the *initial* chord. -/
theorem push_control (h11 : C.Equation11) {ε : ℝ}
    (hb : 0 ≤ b) (hb' : b < 1) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ r : ℝ, 0 < r ∧ r ≤ V.ρ ∧ ∀ x z n,
      ChordChain (power f N) V.ρ b r x z n →
      dist (V.v x z) (V.push x z n) ≤ ‖V.v x z‖ * ε := by
  cases isEmpty_or_nonempty M with
  | inl h => exact ⟨_,V.pos,le_rfl,fun x => isEmptyElim x⟩
  | inr h =>
    have hk := zero_le_one.trans V.bound
    obtain ⟨δ,q,hδ,hq,hq',hs⟩ := ((C.subexp_of_eq11 h11).iterate N).relative_scale
      hb hb' V.positive hk he
    refine ⟨min δ V.ρ,lt_min hδ V.pos,min_le_right _ _,fun x z n hc => ?_⟩
    rw [← V.push_zero x z]
    refine (LinearSpeed.relative_bound _ hq hq' he.le he' n ?_).trans
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right he.le
        (sub_le_self _ (pow_nonneg hq n))) (norm_nonneg _))
    intro i hi
    obtain ⟨hu,hd⟩ := hc (i+1) hi
    apply (V.push_step x z i hu).trans
    refine mul_le_mul_of_nonneg_left (hs i _ _ (by unfold distortion; positivity)
      (C.dist_le_envelope _ le_rfl) dist_nonneg (hd.trans ?_)) (norm_nonneg _)
    exact mul_le_mul (pow_le_pow_of_le_one hb hb'.le (Nat.le_succ i)) (min_le_left _ _)
      (le_min hδ.le V.pos.le) (pow_nonneg hb _)

end Chords
end Cocycle.StepCharts
end OneSided
