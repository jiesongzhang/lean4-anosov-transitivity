module

public import OneSided.JacobianFrames
public import OneSided.Equation11
public import OneSided.LeafDynamics

/-!
# Finite approximations of the transverse derivative

Identify two nearby stable fibers in the same isometric frame. Pulling
both points back and transporting this identification forward defines
a sequence of linear isomorphisms. The increment costs just one
condition number, computed along the source orbit. This avoids an
assumption comparing the contraction rates at unrelated base points.
-/

@[expose] public section

open Function Filter Set Topology
open scoped NNReal
namespace OneSided.Cocycle.StepCharts

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace M]
  {f : M ≃ₜ M} {C : Cocycle (⇑f) E} (H : C.StepCharts)

/-- Identification by a common local frame. No global trivialization
or continuity of the chosen frames is required. -/
def identify (x y : M) : E ≃ₗᵢ[ℝ] E := (H.J x x).trans (H.J x y).symm

theorem step_error (x y : M) (hd : dist x y < H.ρ) (v : E) :
    ‖C.step y (H.identify x y v) - H.identify (f x) (f y) (C.step x v)‖ ≤
      H.L * dist x y ^ H.α * ‖v‖ := by
  have h := (ContinuousLinearMap.le_opNorm _ (H.J x x v)).trans
    (mul_le_mul_of_nonneg_right (H.holder x y hd) (norm_nonneg _))
  rw [← (H.J (f x) (f y)).norm_map (C.step y _ - _), map_sub]
  change ‖H.J (f x) (f y) (C.step y (H.identify x y v)) -
    H.J (f x) (f y) ((H.J (f x) (f y)).symm (H.J (f x) (f x) (C.step x v)))‖ ≤ _
  rw [LinearIsometryEquiv.apply_symm_apply]
  change ‖H.J (f x) (f y) (C.step y (H.identify x y v)) -
    H.J (f x) (f x) (C.step x ((H.J x x).symm (H.J x x v)))‖ ≤ _ * ‖H.J x x v‖ at h
  rwa [LinearIsometryEquiv.symm_apply_apply,LinearIsometryEquiv.norm_map] at h

/-- Moving the identification from time minus n to the present. -/
def approx (N : ℕ) (x y : M) (n : ℕ) : E ≃L[ℝ] E :=
  let g := power f N
  let a := g.symm^[n] x
  let b := g.symm^[n] y
  ((C.block N n a).symm.trans (H.identify a b).toContinuousLinearEquiv).trans
    (C.block N n b)

theorem approx_zero (N : ℕ) (x y : M) :
    H.approx N x y 0 = (H.identify x y).toContinuousLinearEquiv := by
  ext
  simp only [approx,block,Nat.mul_zero,segment]
  rfl

theorem approx_apply (N : ℕ) (x y : M) (n : ℕ) (v : E) :
    H.approx N x y n (C.block N n ((power f N).symm^[n] x) v) =
      C.block N n ((power f N).symm^[n] y)
        (H.identify ((power f N).symm^[n] x) ((power f N).symm^[n] y) v) := by
  simp only [approx,ContinuousLinearEquiv.trans_apply,ContinuousLinearEquiv.symm_apply_apply]
  rfl

theorem block_back (N n : ℕ) (x : M) :
    C.block N (n+1) ((power f N).symm^[n+1] x) =
      (C.block N 1 ((power f N).symm^[n+1] x)).trans
        (C.block N n ((power f N).symm^[n] x)) := by
  unfold block
  rw [Nat.mul_one,Nat.mul_succ,Nat.add_comm (N*n) N,segment_add]
  rw [iterate_succ_apply' (⇑(power f N).symm)]
  rw [show f^[N] ((power f N).symm ((power f N).symm^[n] x)) =
    (power f N).symm^[n] x from (power f N).apply_symm_apply _]

/-- A relative one-block error bound, compared to the image norm. -/
def Compatible (N : ℕ) (K ρ : ℝ) : Prop :=
  ∀ x y, dist x y < ρ → ∀ v,
    ‖C.block N 1 y (H.identify x y v) -
        H.identify (power f N x) (power f N y) (C.block N 1 x v)‖ ≤
      K * dist x y ^ H.α * ‖C.block N 1 x v‖

theorem bound_image (N n : ℕ) (x y : M) (v : E) :
    ‖C.block N n ((power f N).symm^[n] y) v‖ ≤
      ‖(H.approx N x y n).toContinuousLinearMap‖ *
      ‖(C.block N n ((power f N).symm^[n] x)).toContinuousLinearMap‖ * ‖v‖ := by
  let I := H.identify ((power f N).symm^[n] x) ((power f N).symm^[n] y)
  have h := ((H.approx N x y n).toContinuousLinearMap.le_opNorm
    (C.block N n ((power f N).symm^[n] x) (I.symm v))).trans
    (mul_le_mul_of_nonneg_left ((C.block N n _).toContinuousLinearMap.le_opNorm _)
      (norm_nonneg _))
  rw [ContinuousLinearEquiv.coe_coe, H.approx_apply,
    show H.identify _ _ (I.symm v) = v from I.apply_symm_apply v,
    I.symm.norm_map, ← mul_assoc] at h
  exact h

/-- Increment of the normalized operators. The variation estimate is
taken at the new earliest point of the orbit segment. -/
theorem increment {N : ℕ} {K ρ : ℝ} (hc : H.Compatible N K ρ) (hk : 0 ≤ K)
    (x y : M) (n : ℕ)
    (hd : dist ((power f N).symm^[n+1] x) ((power f N).symm^[n+1] y) < ρ) :
    dist (H.approx N x y n).toContinuousLinearMap
      (H.approx N x y (n+1)).toContinuousLinearMap ≤
      ‖(H.approx N x y n).toContinuousLinearMap‖ *
        (distortion (C.block N n ((power f N).symm^[n] x)) * K *
          dist ((power f N).symm^[n+1] x) ((power f N).symm^[n+1] y) ^ H.α) := by
  let g := power f N
  let a := g.symm^[n+1] x
  let b := g.symm^[n+1] y
  let X := C.block N n (g.symm^[n] x)
  let T := C.block N 1 a
  rw [dist_comm,dist_eq_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ (by unfold distortion; positivity) ?_
  intro w
  obtain ⟨v,rfl⟩ := (C.block N (n+1) ((power f N).symm^[n+1] x)).surjective w
  rw [sub_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.coe_coe, H.approx_apply,
    block_back N n x,block_back N n y,ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.trans_apply,H.approx_apply]
  have he := hc a b hd v
  have eq (z : M) : power f N (g.symm^[n+1] z) = g.symm^[n] z := by
    rw [iterate_succ_apply']; exact g.apply_symm_apply _
  change ‖C.block N 1 b (H.identify a b v) -
    H.identify (power f N (g.symm^[n+1] x)) (power f N (g.symm^[n+1] y)) (T v)‖ ≤
      K * dist a b ^ H.α * ‖T v‖ at he
  rw [eq,eq] at he
  have hl : ‖T v‖ ≤ ‖X.symm.toContinuousLinearMap‖ * ‖X (T v)‖ := by
    simpa only [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply] using
      X.symm.toContinuousLinearMap.le_opNorm (X (T v))
  rw [← map_sub]
  refine (H.bound_image N n x y _).trans ?_
  apply (mul_le_mul_of_nonneg_left (he.trans
    (mul_le_mul_of_nonneg_left hl (by positivity))) (by positivity)).trans
  unfold distortion
  exact le_of_eq (by dsimp only [X,T,a,b,g]; ring)

variable [CompactSpace M] [FiniteDimensional ℝ E]

/-- The variation hypothesis for each power follows from the original
one-step estimate, using the very same identifications. -/
theorem compatible (hf : LocallyLipschitz f) (N : ℕ) :
    ∃ K ρ : ℝ, 0 ≤ K ∧ 0 < ρ ∧ H.Compatible N K ρ := by
  obtain ⟨L,hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    isCompact_univ hf.locallyLipschitzOn
  obtain ⟨K,hK,hfwd,hbwd⟩ := H.bounds
  induction N with
  | zero =>
    refine ⟨0,1,le_rfl,zero_lt_one,fun x y _ v => ?_⟩
    change ‖H.identify x y v - H.identify x y v‖ ≤ 0 * _ * _
    rw [sub_self,norm_zero,zero_mul,zero_mul]
  | succ n ih =>
    obtain ⟨R,r,hR,hr,h⟩ := ih
    let P := (L : ℝ) ^ n
    have hP : 0 ≤ P := pow_nonneg L.coe_nonneg n
    have hα := Real.rpow_nonneg hP H.α
    have h0 := H.nonneg
    obtain ⟨δ,hδ,hsmall⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous (f.continuous.iterate n)) _ H.radius
    refine ⟨(K*R + H.L * P ^ H.α) * K,min r δ,by positivity,lt_min hr hδ,?_⟩
    intro x y hxy v
    let X := C.block n 1 x
    let Y := C.block n 1 y
    let a := f^[n] x
    let b := f^[n] y
    have hd : dist a b ≤ P * dist x y := by
      simpa only [NNReal.coe_pow] using ((lipschitzOnWith_univ.mp hL).iterate n).dist_le_mul x y
    have hrpow := Real.rpow_le_rpow dist_nonneg hd H.positive.le
    rw [Real.mul_rpow hP dist_nonneg] at hrpow
    have h₁ : ‖C.step b (Y (H.identify x y v)) - C.step b (H.identify a b (X v))‖ ≤
        K * (R * dist x y ^ H.α * ‖X v‖) := by
      rw [← map_sub]
      exact ((C.step b).toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul (hfwd b) (h x y (lt_min_iff.mp hxy).1 v) (norm_nonneg _) hK.le)
    have h₂ := (H.step_error a b (hsmall (lt_min_iff.mp hxy).2) (X v)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow H.nonneg) (norm_nonneg _))
    have h₃ : ‖X v‖ ≤ K * ‖C.step a (X v)‖ := by
      have hu := ((C.step a).symm.toContinuousLinearMap.le_opNorm (C.step a (X v))).trans
        (mul_le_mul_of_nonneg_right (hbwd a) (norm_nonneg _))
      rwa [ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply] at hu
    have h₄ := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₁ h₂)
    have h₅ : ‖C.step b (Y (H.identify x y v)) -
        H.identify (f a) (f b) (C.step a (X v))‖ ≤
        (K*R + H.L * P ^ H.α) * K * dist x y ^ H.α * ‖C.step a (X v)‖ := by
      apply h₄.trans
      calc
        _ = ((K*R + H.L * P ^ H.α) * dist x y ^ H.α) * ‖X v‖ := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans_eq (by ring)
    simp only [X,Y,a,b,block,Nat.mul_one] at h₅
    simp only [block,Nat.mul_one,segment,ContinuousLinearEquiv.trans_apply]
    change ‖_ - H.identify (f^[n+1] x) (f^[n+1] y) _‖ ≤ _
    rw [iterate_succ_apply', iterate_succ_apply']
    exact h₅

end OneSided.Cocycle.StepCharts
