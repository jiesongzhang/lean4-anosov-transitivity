module

public import OneSided.LeafDifferential
public import OneSided.Geometry

/-!
# Lift estimates on the actual pullbacks of a stable disk

The one-block normalized log determinant is assumed Hölder on short
intrinsic arcs. Contraction and the operator norms of the full block
product give all Jacobian samples on every pullback, using the same
center determinant throughout a plaque. The two remaining disk inputs
are the terminal box and the short local holonomy patches.
-/

@[expose] public section

open Function Metric Set
namespace OneSided

variable {M E : Type} [MetricSpace M] [CompactSpace M] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {f : M ≃ₜ M} {N d : ℕ} {D : ℕ → ℝ} {G : Charts d D}
  {A : PathAtlas (power f N)} {C : Cocycle (⇑f) E} {B : G.Distortion}

/-- A single analytic input for every disk and every pullback time.
Only a scalar speed function needs to be continuous. The opposite speed
will follow from continuity of the condition number. -/
structure IntrinsicProfile (A : PathAtlas (power f N)) (C : Cocycle (⇑f) E)
    (B : G.Distortion) where
  differential : LeafDifferential A C
  norm_cont : ∀ k, Continuous fun x => LinearSpeed.upper (C.block N k x)
  expansion : A.H ≤ G.H
  envelope : ∀ j, C.envelope (N*j) ≤ D j
  R : ℝ
  gap_margin : 2 * (G.H * G.ρ₀) < R
  radius_margin : ∀ n, Real.exp (B.L / (1 - B.q)) * G.δ n < R
  K : ℝ
  α : ℝ
  nonneg : 0 ≤ K
  positive : 0 < α
  constant : K * R ^ α ≤ B.L
  rate : A.θ ^ α ≤ B.q
  holder : ∀ x (p q : OrbitLeaf A x), dist p q ≤ R →
    |C.blockJac N p.pt - C.blockJac N q.pt| ≤ K * dist p q ^ α

namespace IntrinsicProfile

open OrbitLeaf LinearSpeed
variable [Nontrivial E]

omit [CompactSpace M] in
/-- Continuity of the reciprocal inverse norm requires no global frame. -/
theorem lower_cont_of_norm (C : Cocycle (⇑f) E) (N k : ℕ)
    (h : Continuous fun x => upper (C.block N k x)) :
    Continuous fun x => lower (C.block N k x) := by
  have he (x : M) : lower (C.block N k x) =
      upper (C.block N k x) / distortion (C.block N k x) := by
    have hp := (upper_pos (C.block N k x)).ne'
    change _ = _ / (upper (C.block N k x) * upper (C.block N k x).symm)
    rw [div_mul_eq_div_div, div_self hp, one_div]
    rfl
  simp only [he]
  exact h.div (C.regular (N*k)) (fun _ => (zero_lt_one.trans_le (distortion_ge_one _)).ne')

variable [FiniteDimensional ℝ E] (I : IntrinsicProfile A C B)

/-- The normalized determinant is evaluated at the actual pulled-back
point and the actual reference point of this disk. -/
theorem sample {x : M} {k j : ℕ} (hk : k ≤ j) (z w : OrbitLeaf A x)
    (hd : dist z w ≤ I.R) :
    SmoothDynamics.JacobianSample k B.L B.q (D j)
      (Real.exp (logJac (C.block N k w.pt)))
      (lower (C.block N k z.pt)) (upper (C.block N k z.pt)) := by
  let g := power f N
  let r (i : ℕ) := dist (iterate A x i z) (iterate A x i w)
  let a (i : ℕ) := C.blockJac N (g^[i] z.pt)
  let b (i : ℕ) := C.blockJac N (g^[i] w.pt)
  have hR : 0 ≤ I.R := dist_nonneg.trans hd
  have hdist (i : ℕ) : r i ≤ A.θ ^ i * I.R :=
    (iterate_contract i z w).trans (mul_le_mul_of_nonneg_left hd (pow_nonneg A.nonneg i))
  have hd' (i : ℕ) : r i ≤ I.R :=
    (hdist i).trans (mul_le_of_le_one_left hR (pow_le_one₀ A.nonneg A.lt.le))
  have decay (i : ℕ) : |a i - b i| ≤ B.L * B.q ^ i := by
    have h := I.holder _ _ _ (hd' i)
    rw [iterate_pt,iterate_pt] at h
    calc
      _ ≤ I.K * r i ^ I.α := h
      _ ≤ I.K * (A.θ ^ i * I.R) ^ I.α := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg (hdist i) I.positive.le) I.nonneg
      _ = I.K * I.R ^ I.α * (A.θ ^ I.α) ^ i := by
        rw [Real.mul_rpow (pow_nonneg A.nonneg i) hR, ← Real.rpow_natCast_mul A.nonneg,
          mul_comm (i : ℝ) I.α, Real.rpow_mul_natCast A.nonneg]
        ring
      _ ≤ B.L * B.q ^ i := mul_le_mul I.constant
        (pow_le_pow_left₀ (Real.rpow_nonneg A.nonneg _) I.rate _)
        (pow_nonneg (Real.rpow_nonneg A.nonneg _) _) B.nonneg
  refine ⟨a,b,fun i _ => decay i, congrArg Real.exp (C.block_logJac N k w.pt), ?_, ?_, ?_⟩
  · exact (le_mean _).trans_eq (congrArg Real.exp (C.block_logJac N k z.pt))
  · exact (congrArg Real.exp (C.block_logJac N k z.pt)).symm.le.trans (mean_le _)
  · exact spread _ ((C.dist_le_envelope _ (Nat.mul_le_mul_left N hk)).trans (I.envelope j))

/-- Construct the full lifted-plaque input. There is no dependence on
the complement, its distance to the center, or the chosen disk. -/
noncomputable def liftData {x : M} {k j : ℕ} (hk : k ≤ j) (p : OrbitLeaf A x) :
    B.LiftData j k (back A x k) p where
  J := Real.exp (logJac (C.block N k (back A x k p).pt))
  R := I.R
  gap_margin := I.gap_margin
  radius_margin := I.radius_margin
  lower z := lower (C.block N k z.pt)
  upper z := upper (C.block N k z.pt)
  lower_cont := ((lower_cont_of_norm C N k (I.norm_cont k)).comp continuous_pt).continuousOn
  upper_cont := ((I.norm_cont k).comp continuous_pt).continuousOn
  sample z hz := I.sample hk z _ (mem_closedBall.mp hz)
  speeds z _ _ _ hl hh := I.differential.speeds k z hl hh

end IntrinsicProfile

namespace Charts.Distortion

variable {Y : Type} [MetricSpace Y] {x : M} {j : ℕ}
  {F : OrbitLeaf A x → Y} {o : OrbitLeaf A x} {r : ℝ} {E₀ : Set (OrbitLeaf A x)}

open OrbitLeaf

/-- What remains to check on an individual prefix disk. The same
canonical pullbacks appear in the terminal box and in every patch. -/
structure IntrinsicDisk (B : G.Distortion) (A : PathAtlas (power f N)) {x : M}
    (j : ℕ) (F : OrbitLeaf A x → Y) (o : OrbitLeaf A x) (r : ℝ)
    (E₀ : Set (OrbitLeaf A x)) where
  scale : ℝ
  tail_le : G.tail ≤ scale
  delta_le : ∀ n, Real.exp (B.L / (1 - B.q)) * G.δ n ≤ scale
  box : ∀ U ⊆ closedBall o r, IsPreconnected U → ∀ u ∈ U,
    MapsTo (back A x j) U (closedBall (back A x j u) scale) →
      ∀ w ∈ U, dist (F w) (F u) ≤ G.A
  patch : ∀ k < j, ∀ u ∈ closedBall o r,
    G.ρ₀ ≤ infDist (back A x k u) (back A x k '' E₀) → ∀ (n : ℕ) (v : ℝ), 0 < v →
    closedBall u v ⊆ closedBall o r →
    MapsTo (back A x k) (closedBall u v)
      (closedBall (back A x k u) (Real.exp (B.L / (1 - B.q)) * G.δ n)) →
    Nonempty (G.PatchData n j k F u v)

/-- In particular `DiskData.lift` is a consequence of the same local
derivative input for all `k ≤ j`. -/
noncomputable def IntrinsicDisk.toDisk [Nontrivial E] [FiniteDimensional ℝ E]
    (P : B.IntrinsicDisk A j F o r E₀) (I : IntrinsicProfile A C B) :
    B.DiskData j F o r E₀ where
  Z k := OrbitLeaf A ((power f N).symm^[k] x)
  paths _ := OrbitLeaf.segments A _
  back := OrbitLeaf.back A x
  initial := back_initial A x
  expand k _ p q := (back_expand k p q).trans
    (mul_le_mul_of_nonneg_right I.expansion dist_nonneg)
  scale := P.scale
  tail_le := P.tail_le
  delta_le := P.delta_le
  box := P.box
  lift _ hk p _ _ := ⟨I.liftData hk p⟩
  patch := P.patch

end Charts.Distortion
end OneSided
