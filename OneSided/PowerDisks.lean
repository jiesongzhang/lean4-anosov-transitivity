module

public import OneSided.BlockAtlas

/-!
# Intrinsic atlases for powers from single-step moving graphs

The charts refer to `g`, while the contraction in the ambient metric may
be available only for `g^N`. Uniform continuity over one block fills in
all the intermediate times. The interpolation uses the forward graph of
the original map and hence controls every intermediate image of the arc.
-/

@[expose] public section
open Function Metric unitInterval

namespace OneSided.CrossCharts

variable {M S U : Type} [MetricSpace M] [MetricSpace S] [MetricSpace U]
  {g : M ≃ₜ M} (C : CrossCharts g S U)

/-- A single positive scale keeps all intermediate iterates inside the
moving boxes for any sufficiently close pair in a core of the power. -/
theorem power_near [CompactSpace M] (N : ℕ) (hN : 0 < N) (R : OrbitRates (power g N)) :
    ∃ δ > (0 : ℝ), ∀ x y, y ∈ orbitCore (power g N) R.γ x → dist x y < δ →
      ∀ n : ℕ, dist (g^[n] x) (g^[n] y) < C.ρ := by
  let block (x : M) (i : Fin N) := g^[i.val] x
  have hc : Continuous block := continuous_pi fun i => g.continuous.iterate i.val
  obtain ⟨δ,hδ,hblock⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hc) C.ρ C.pos
  refine ⟨δ,hδ,fun x y hy hd n => ?_⟩
  have near (k : ℕ) : dist ((power g N)^[k] x) ((power g N)^[k] y) < δ :=
    (R.contract x x y (fun _ => by rw [dist_self]; exact R.radius_pos.le) hy k).trans_lt
      ((mul_le_of_le_one_left dist_nonneg (pow_le_one₀ R.nonneg R.lt.le)).trans_lt hd)
  have h := (dist_pi_lt_iff C.pos).mp (hblock (near (n / N))) ⟨n % N, Nat.mod_lt n hN⟩
  rw [← Nat.mod_add_div n N, iterate_add_apply, iterate_add_apply, iterate_mul]
  exact h

variable [BoundedSpace S] [BoundedSpace U] [CompleteSpace S] [CompleteSpace U]

/-- Staying in the moving boxes suffices for a connecting arc whose
entire forward orbit has exponentially decreasing Lipschitz bounds. -/
theorem traced_arc (seg : HasSegments S) {x y : M}
    (near : ∀ n : ℕ, dist (g^[n] x) (g^[n] y) < C.ρ) :
    ∃ c : I → M, c 0 = x ∧ c 1 = y ∧ ∀ (n : ℕ) (s t : I),
      dist (g^[n] (c s)) (g^[n] (c t)) ≤
        (C.q : ℝ)^n * (C.A * C.B * dist x y * dist s t) := by
  choose p hp hb using fun n => C.lift _ _ (near n)
  have hf : C.Follows x p := by
    intro n
    rw [hp,hp,iterate_succ_apply' g n y]
  obtain ⟨P,_,hP,huniq,hcomp,_⟩ := C.forward_graph x
  have hx : P C.o.1 = fun _ => C.o := huniq _ (C.follows_center x)
  have hy : P (p 0).1 = p := huniq _ hf
  obtain ⟨c,h₀,h₁,hc⟩ := seg.arc C.o.1 (p 0).1
  refine ⟨fun t => C.φ x (P (c t) 0), ?_, ?_, fun n s t => ?_⟩
  · dsimp only
    rw [h₀,hx,C.center]
  · dsimp only
    rw [h₁,hy]
    exact hp 0
  rw [C.follows_image (hP _), C.follows_image (hP _)]
  have hst := (hc s t).trans (mul_le_mul_of_nonneg_right (max_le_iff.mp (hb 0)).1 dist_nonneg)
  apply (C.chart _ _ _).trans
  apply (mul_le_mul_of_nonneg_left ((hcomp _ _ n).trans
    (mul_le_mul_of_nonneg_left hst (pow_nonneg C.q.coe_nonneg n))) C.posA.le).trans
  change C.A * ((C.q : ℝ)^n * (C.B * dist x y * dist s t)) ≤ _
  rw [mul_left_comm C.A, ← mul_assoc C.A, ← mul_assoc C.A]

variable [CompactSpace M]

/-- This arc lies inside the original power core. The constants `A,B`
belong to the charts of the single step. -/
theorem power_arcs (N : ℕ) (hN : 0 < N) (R : OrbitRates (power g N)) (seg : HasSegments S) :
    ∃ δ > (0 : ℝ), CoreArcs (power g N) R.γ δ (C.A * C.B) := by
  obtain ⟨r,hr,near⟩ := C.power_near N hN R
  have hAB := mul_pos C.posA C.posB
  refine ⟨min r (R.γ / (C.A * C.B)), lt_min hr (div_pos R.radius_pos hAB), ?_⟩
  intro x y hy hd
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hd
  obtain ⟨c,hx,hyp,hc⟩ := C.traced_arc seg (near x y hy h₁)
  refine ⟨c,hx,hyp,fun t n => ?_,fun s t => ?_⟩
  · have ht : dist t (0 : I) ≤ 1 := by
      change dist (t : ℝ) 0 ≤ 1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg t.2.1]
      exact t.2.2
    have h := hc (N*n) t 0
    rw [hx, iterate_mul] at h
    apply h.trans
    have hxy : C.A * C.B * dist x y ≤ R.γ := by
      rw [mul_comm]
      exact ((lt_div_iff₀ hAB).mp h₂).le
    have hpos := mul_nonneg hAB.le (dist_nonneg (x := x) (y := y))
    exact (mul_le_of_le_one_left (mul_nonneg hpos dist_nonneg)
      (pow_le_one₀ C.q.coe_nonneg (NNReal.coe_lt_one.mpr C.lt).le)).trans
      ((mul_le_of_le_one_right hpos ht).trans hxy)
  · simpa only [iterate_zero_apply, pow_zero, one_mul] using hc 0 s t

/-- A path atlas for the power without requiring a one-step orbit rate. -/
noncomputable def power_atlas (N : ℕ) (hN : 0 < N) (R : OrbitRates (power g N))
    (seg : HasSegments S) : PathAtlas (power g N) where
  toOrbitRates := R
  δ := (C.power_arcs N hN R seg).choose
  C := C.A * C.B
  small_pos := (C.power_arcs N hN R seg).choose_spec.1
  C_pos := mul_pos C.posA C.posB
  arcs := (C.power_arcs N hN R seg).choose_spec.2

end OneSided.CrossCharts
