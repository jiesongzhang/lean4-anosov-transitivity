module

public import OneSided.SpectrumBridgeOrbit
public import OneSided.BlockPowers

/-!
# The intrinsic metric is independent of the power

Short enough contracting arcs for one power stay uniformly inside the
forward cores of any other power. They satisfy that atlas's orbit bounds
without any change of speed. Bisection then gives the same statement
for arbitrarily long paths. Thus even the metric on a lifted leaf is
independent of the choice of adapted power and of the path atlas.
-/

@[expose] public section

open Function Filter Topology Metric Set
open scoped unitInterval
namespace OneSided

variable {M : Type} [MetricSpace M] [CompactSpace M] {f : M ≃ₜ M}
    {N K : ℕ} (A : PathAtlas (power f N)) (B : PathAtlas (power f K))
    (hN : 0 < N)

include hN in
/-- A sufficiently short path for the first atlas is admissible,
at the same speed, for the second. -/
theorem PathAtlas.local_transfer :
    ∃ r > (0 : ℝ), ∀ x y L, L ≤ r → Reach (power f N) A.θ L x y →
      Reach (power f K) B.θ L x y := by
  let block (x : M) (i : Fin N) := f^[i.val] x
  have hc : Continuous block := continuous_pi fun i => f.continuous.iterate i.val
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hc) B.γ B.radius_pos
  refine ⟨δ/2,half_pos hδ,fun x y L hL h => ?_⟩
  have h₀ := h.nonneg
  obtain ⟨c,hx,hy,hc⟩ := h
  have hcore (t : I) : c t ∈ orbitCore (power f K) B.γ x := by
    intro k
    let a := K * k
    have hs : dist ((power f N)^[a/N] (c t)) ((power f N)^[a/N] x) < δ := by
      rw [← hx]
      refine (hc _ _ _).trans_lt ?_
      have ht : dist t 0 ≤ 1 := by
        rw [Subtype.dist_eq,Real.dist_eq]
        change |(t : ℝ) - 0| ≤ 1
        rw [sub_zero,abs_of_nonneg t.2.1]
        exact t.2.2
      apply lt_of_le_of_lt _ (hL.trans_lt (half_lt_self hδ))
      exact (mul_le_of_le_one_right (mul_nonneg (pow_nonneg A.nonneg _) h₀) ht).trans
        (mul_le_of_le_one_left h₀ (pow_le_one₀ A.nonneg A.lt.le))
    have hv := (dist_pi_lt_iff B.radius_pos).mp (hu hs) ⟨a%N,Nat.mod_lt a hN⟩
    change dist ((⇑f)^[K]^[k] _) ((⇑f)^[K]^[k] _) ≤ _
    rw [← iterate_mul]
    change dist (f^[a] _) (f^[a] _) ≤ _
    rw [← Nat.mod_add_div a N,iterate_add_apply,iterate_add_apply,iterate_mul]
    exact hv.le
  refine ⟨c,hx,hy,fun n s t => (B.contract _ _ _ (hcore s) (hcore t) n).trans ?_⟩
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg B.nonneg n)
  simpa only [iterate_zero_apply,pow_zero,one_mul] using hc 0 s t

include hN in
theorem PathAtlas.transfer {x y : M} {L : ℝ} (h : Reach (power f N) A.θ L x y) :
    Reach (power f K) B.θ L x y := by
  obtain ⟨r,hr,hl⟩ := A.local_transfer B hN
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (L/r) (show 1 < (2 : ℝ) by norm_num)
  have hL : L ≤ 2^n * r := ((div_lt_iff₀ hr).mp hn).le
  clear hn
  induction n generalizing x y L with
  | zero => rw [pow_zero,one_mul] at hL; exact hl _ _ _ hL h
  | succ n ih =>
    rw [pow_succ] at hL
    have hb : L/2 ≤ 2^n * r := by linarith
    have h₀ := h.nonneg
    obtain ⟨c,hc⟩ := h
    let m : I := ⟨1/2,by norm_num⟩
    have ht : Reach (power f N) A.θ (L/2) x (c m) := by
      have he := hc.subarc 0 m
      rw [hc.1,show dist (0 : I) m = 1/2 by norm_num [Subtype.dist_eq,Real.dist_eq,m]] at he
      simpa only [div_eq_mul_inv,one_mul] using he
    have hu : Reach (power f N) A.θ (L/2) (c m) y := by
      have he := hc.subarc m 1
      rw [hc.2.1,show dist m (1 : I) = 1/2 by norm_num [Subtype.dist_eq,Real.dist_eq,m]] at he
      simpa only [div_eq_mul_inv,one_mul] using he
    have he := (ih ht hb).join (ih hu hb) B.nonneg (by positivity) (by positivity)
    rwa [add_halves] at he

/-- The identity on projected points is an isometry for the two
intrinsic metrics, even when their defining powers differ. -/
noncomputable def OrbitLeaf.changePower (hN : 0 < N) (hK : 0 < K) (x : M) :
    OrbitLeaf A x ≃ᵢ OrbitLeaf B x where
  toFun p := ⟨p.pt,(asymptotic_power_iff f hK _ _).mpr
    ((asymptotic_power_iff f hN _ _).mp p.stable)⟩
  invFun p := ⟨p.pt,(asymptotic_power_iff f hN _ _).mpr
    ((asymptotic_power_iff f hK _ _).mp p.stable)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  isometry_toFun := Isometry.of_dist_eq fun p q => by
    exact le_antisymm (OrbitLeaf.dist_le _ _ (A.transfer B hN (p.reach_dist q)))
      (OrbitLeaf.dist_le _ _ (B.transfer A hK (OrbitLeaf.reach_dist _ _)))

end OneSided
