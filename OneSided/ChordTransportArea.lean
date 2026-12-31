module

public import OneSided.HolonomyStop
public import OneSided.ChordArea

/-!
# Hausdorff area directly from transported chord comparisons

At the stopping time the linear transport is already almost an
isometry on short legs. Absorb the relative errors before changing
the base points. This route to area uses only pointwise slopes and
does not require continuity of the limiting linear transports.
-/

@[expose] public section

open Filter Metric Set Topology
namespace OneSided.Cocycle.StepCharts.Chords

variable {M E : Type} [MetricSpace M] [CompactSpace M] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
  {f : M ≃ₜ M} {N : ℕ} {C : Cocycle (⇑f) E} {H : C.StepCharts}
  {A : PathAtlas (power f N)} {U : PathAtlas (power f N).symm} (V : H.Chords A)

omit [FiniteDimensional ℝ E] [Nontrivial E] in
private theorem upper {e ε : ℝ} (he : e ≤ 1/2) (he' : e ≤ ε/24) (hε : 0 < ε)
    {T : E ≃L[ℝ] E} (hT : ‖T.toContinuousLinearMap‖ ≤ 1 + e + e) {u v : E}
    (hd : dist v (T u) ≤ e * (‖v‖ + 9 * ‖u‖)) :
    ‖v‖ ≤ (1 + ε) * ‖u‖ := by
  have hl : ‖T u‖ ≤ (1 + e + e) * ‖u‖ :=
    (T.toContinuousLinearMap.le_opNorm _).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))
  rw [dist_eq_norm] at hd
  apply le_of_mul_le_mul_left _ (show 0 < 1-e by linarith)
  have h' : 1+11*e ≤ (1-e)*(1+ε) := by linarith [mul_le_mul_of_nonneg_right he hε.le]
  linarith only [norm_le_insert' v (T u),hd,hl,mul_le_mul_of_nonneg_right h' (norm_nonneg u)]

/-- The upper chord comparison follows from the linear estimates at
each base pair. There is no derivative identification hypothesis. -/
theorem chordControl (hf : LocallyLipschitz f) (h11 : C.Equation11)
    (U : PathAtlas (power f N).symm) : ChordControl U V.v := by
  intro ε hε
  let e := min (1/2) (ε/24)
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have he' : e ≤ 1 := (min_le_left _ _).trans (by norm_num)
  obtain ⟨δ,q,hδ,hq,hq',ht⟩ := H.uniform_holonomy hf h11 U he
  have hu : H.UniformTail N U δ := by
    refine ⟨q,hq,hq',fun x y hxy => ?_⟩
    obtain ⟨T,hT,hb,_,_,hn⟩ := ht x y hxy
    exact ⟨T,hT,fun n => (hb n).trans (mul_le_of_le_one_left (pow_nonneg hq _) he'),
      hn.trans (by linarith)⟩
  obtain ⟨d,hd,happ⟩ := V.approximation h11 hu hδ he he' 0
  refine ⟨δ,V.ρ,hδ,V.pos,fun x y hxy => ?_⟩
  obtain ⟨T,_,hb,_,_,hn⟩ := ht x y hxy
  filter_upwards [prod_mem_nhds (ball_mem_nhds x hd) (ball_mem_nhds y hd)] with p hp
  intro hz hw hp' hne
  obtain ⟨n,_,hn'⟩ := happ x p.1 y p.2 hz hw hxy hp'
    ((dist_comm _ _).trans_le (mem_ball.mp hp.1).le)
    ((dist_comm _ _).trans_le (mem_ball.mp hp.2).le) hne
  refine upper (min_le_left _ _) (min_le_right _ _) hε ?_ hn'
  have hl := (hb n).trans (mul_le_of_le_one_right he.le (pow_le_one₀ hq hq'.le))
  rw [dist_eq_norm] at hl
  exact (norm_le_insert' _ T.toContinuousLinearMap).trans (add_le_add hn hl)

theorem shortSlopes (hf : LocallyLipschitz f) (h11 : C.Equation11)
    (B : LocalRectangle A U) (D : LeafDifferential A C)
    (hv : ∀ x z, V.v x z = D.coord x z - D.coord x x) : B.ShortSlopes := by
  have hc := V.chordControl hf h11 U
  rw [show V.v = (fun x z => D.coord x z - D.coord x x) from funext fun x => funext (hv x)] at hc
  exact D.shortSlopes B hc

variable [MeasurableSpace M] [BorelSpace M]

/-- Actual slide bounds for all branches and all backward times from the
one-step Taylor and transverse chord data. -/
noncomputable def localHolonomy (hf : LocallyLipschitz f) (h11 : C.Equation11)
    (B : LocalRectangle A U) (D : LeafDifferential A C)
    (hv : ∀ x z, V.v x z = D.coord x z - D.coord x x)
    (hd : A.HausdorffDisks (Module.finrank ℝ E)) : LocalHolonomy A U hd.volumes.total :=
  ((V.shortSlopes hf h11 B D hv).areaBound hd).localHolonomy

end OneSided.Cocycle.StepCharts.Chords
