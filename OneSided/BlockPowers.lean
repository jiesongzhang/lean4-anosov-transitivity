module

public import OneSided.PowerRates
public import OneSided.PowerDisks
public import OneSided.BlockTransitivity

/-!
# Intrinsic atlases for all sufficiently high powers

The contraction over a long string of boxes pays for both endpoint
coordinate changes. Short arcs are constructed with the original
one-step boxes. No new coordinate assumptions for a power are needed.
-/

@[expose] public section
open Filter Function Metric Set Topology
namespace OneSided

variable {M S U : Type} [MetricSpace M] [CompactSpace M] {g : M ≃ₜ M}

/-- A positive power together with both actual path atlases and their intersections. -/
structure AtlasPower (g : M ≃ₜ M) where
  N : ℕ
  positive : 0 < N
  pair : AtlasPair (power g N)

/-- Passing to a positive power does not alter the full asymptotic class. -/
theorem asymptotic_power_iff (g : M ≃ₜ M) {N : ℕ} (hN : 0 < N) (x y : M) :
    Asymptotic (power g N) x y ↔ Asymptotic g x y := by
  constructor
  · intro h
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let block (z : M) (i : Fin N) := g^[i.val] z
    have hc : Continuous block := continuous_pi fun i => g.continuous.iterate i.val
    obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous hc) ε hε
    obtain ⟨k,hk⟩ := eventually_atTop.mp (h.eventually_lt_const hδ)
    filter_upwards [eventually_ge_atTop (k*N)] with n hn
    have b := (dist_pi_lt_iff hε).mp (hu (hk (n/N) ((Nat.le_div_iff_mul_le hN).mpr hn)))
      ⟨n % N,Nat.mod_lt n hN⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, ← Nat.mod_add_div n N,
      iterate_add_apply, iterate_add_apply, iterate_mul]
    exact b
  · intro h
    have ht : Tendsto (fun n => N*n) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hN) tendsto_id
    apply (h.comp ht).congr'
    filter_upwards with n
    change dist (g^[N*n] x) (g^[N*n] y) = dist ((⇑g)^[N]^[n] x) ((⇑g)^[N]^[n] y)
    rw [iterate_mul]

/-- The intrinsic metric comes from a power. The carriers and both
asymptotic relations in the product assertion are for the original map. -/
theorem AtlasPower.original_product (L : AtlasPower g) :
    ∃ W : Plaques (power g L.N), (∀ x, range (W.incl x) = Dynamics.stableSet g x) ∧
      LocalProduct g W.S W.o W.incl := by
  let A := L.pair.forward
  let I := A.paired L.pair.backward L.pair.fixed.shadowing
  let W := A.plaques I
  refine ⟨W,fun x => ?_,?_⟩
  · change range ((A.plaques I).incl x) = _
    rw [A.range_eq I x]
    exact Set.ext fun y => (asymptotic_power_iff g L.positive y x).trans
      (mem_stableSet_iff_asymptotic g x y).symm
  intro a r hr
  obtain ⟨V,hV,ha,h⟩ := W.product a r hr
  refine ⟨V,hV,ha,fun y hy => ?_⟩
  obtain ⟨⟨z,hz,hs⟩,w,hw,hu⟩ := h y hy
  exact ⟨⟨z,hz,(asymptotic_power_iff g.symm L.positive _ _).mp hs⟩,
    w,hw,(asymptotic_power_iff g.symm L.positive _ _).mp hu⟩

namespace BlockCharts

variable [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U] (B : BlockCharts g S U)
  (hf : LocallyLipschitz g) (hi : LocallyLipschitz g.symm)

include B in
theorem power_shadowing {N : ℕ} (hN : 0 < N) : Dynamics.HasTwoSidedShadowing (power g N) := by
  have e : power g N = g ^ N := Homeomorph.ext fun x => (Dynamics.homeomorph_pow_eq_iterate g N x).symm
  rw [e]
  exact B.shadowing.pow hN

include B hf hi in
/-- No comparison between the one-step rate and the chart constants.
The construction works simultaneously for every sufficiently large N. -/
theorem power_pairs : ∀ᶠ N : ℕ in atTop, Nonempty (AtlasPair (power g N)) := by
  obtain ⟨_,_,C,_⟩ := B.boxes
  obtain ⟨V,_⟩ := C.reverse
  filter_upwards [C.eventually_power_rates hf hi, eventually_gt_atTop 0] with N h hN
  obtain ⟨D⟩ := h
  let F := C.power_atlas N hN D.forward (segments_closedBall _ _)
  let G := V.power_atlas N hN D.backward (segments_closedBall _ _)
  obtain ⟨ε,hε,hb⟩ := bracket_of_shadowing (B.power_shadowing hN)
    (lt_min F.radius_pos G.radius_pos)
  refine ⟨F,G,ε,hε,fun x y hxy => ?_⟩
  obtain ⟨w,hs,hu⟩ := hb x y hxy
  exact ⟨w,fun n => (hs n).trans (min_le_left _ _),
    fun n => (hu n).trans (min_le_right _ _)⟩

/-- Select the power and its geometry before any distortion or slide data. -/
noncomputable def adapted (B : BlockCharts g S U) (hf : LocallyLipschitz g)
    (hi : LocallyLipschitz g.symm) : AtlasPower g := by
  apply Classical.choice
  obtain ⟨N,hN,⟨L⟩⟩ := ((eventually_gt_atTop 0).and (B.power_pairs hf hi)).exists
  exact ⟨N,hN,L⟩

include B hf hi in
/-- No distortion, recurrence, measure, slide or one-step gap hypothesis. -/
theorem original_product :
    ∃ (N : ℕ) (_ : 0 < N) (W : Plaques (power g N)),
      (∀ x, range (W.incl x) = Dynamics.stableSet g x) ∧ LocalProduct g W.S W.o W.incl :=
  ⟨_,(B.adapted hf hi).positive,(B.adapted hf hi).original_product⟩

variable [ConnectedSpace M] [Nontrivial M] [MeasurableSpace M] [BorelSpace M] [Nontrivial S]

/-- The only additional geometry here concerns measured disks and
transport in inverse basins. The limit uses the original time scale. -/
theorem transitive_of_adapted (J : M → M → S ≃ₗᵢ[ℝ] S)
    (hJ : FiberCocycle.ContinuousInFrames (g := ⇑g) (V := fun _ => S) B.stable J)
    (I : (B.adapted hf hi).pair.Slides (B.cocycle J hJ)) (h : B.ZeroRate) : Transitive g :=
  transitive_of_measured_charts (B.cocycle J hJ) (B.adapted hf hi).pair.fixed I
    ((B.equation11_iff J hJ).mpr h)

end BlockCharts
end OneSided
