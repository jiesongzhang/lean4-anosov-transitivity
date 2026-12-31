module

public import OneSided.HausdorffArea
public import OneSided.HolonomyLimit
public import OneSided.LeafDifferential

/-!
# The scalar area estimate from identification of the derivative

The geometric input is a first-order comparison of a local unstable
bracket with the limit of the linear transports, in coordinates
normalized at the two endpoints. Convergence and uniform bounds for
the transports come from the cocycle. The comparison need only hold
at the specified point, with no uniform neighborhood or error modulus.
-/

@[expose] public section

open Filter Function Metric Set Topology
namespace OneSided.LocalRectangle

variable {M E : Type} [MetricSpace M] [CompactSpace M] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {f : M ≃ₜ M} {N : ℕ} {C : Cocycle (⇑f) E}
  {A : PathAtlas (power f N)} {U : PathAtlas (power f N).symm}

/-- A strict derivative test for short brackets. The test is conditional
on convergence of the linear transports. In particular, it does not
assume an estimate for the operators or the area of their images. -/
def StrictHolonomy (B : LocalRectangle A U) (D : LeafDifferential A C)
    (H : C.StepCharts) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ x y (z : OrbitLeaf A x), dist y z.pt < B.ε →
    B.meet y z.pt ∈ U.disk z.pt r → ∀ T : E ≃L[ℝ] E,
    Tendsto (fun n => (H.approx N z.pt (B.meet y z.pt) n).toContinuousLinearMap)
      atTop (𝓝 T.toContinuousLinearMap) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ p : OrbitLeaf A x × OrbitLeaf A x in 𝓝 (z,z),
      ‖D.coord (B.meet y z.pt) (B.meet y p.1.pt) - D.coord (B.meet y z.pt) (B.meet y p.2.pt) -
        T (D.coord z.pt p.1.pt - D.coord z.pt p.2.pt)‖ ≤
        ε * ‖D.coord z.pt p.1.pt - D.coord z.pt p.2.pt‖

private theorem tolerance {ε : ℝ} (he : 0 < ε) :
    ∃ e : ℝ, 0 < e ∧ (1+e)*(1+e+e)*(1+e) ≤ 1+ε := by
  have h : Tendsto (fun e : ℝ => (1+e)*(1+e+e)*(1+e)) (𝓝[>] 0) (𝓝 1) := by
    have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using ((ht.const_add 1).mul ((ht.const_add 1).add ht)).mul (ht.const_add 1)
  obtain ⟨e,he₀,hb⟩ := (eventually_mem_nhdsWithin.and
    (h.eventually_lt_const (lt_add_of_pos_right 1 he))).exists
  exact ⟨e,he₀,hb.le⟩

private theorem coordinate_bound {e : ℝ} {a b c d : E} {T : E ≃L[ℝ] E}
    (hT : ‖T.toContinuousLinearMap‖ ≤ 1+e)
    (h : ‖c - d - T (a - b)‖ ≤ e * ‖a - b‖) : dist c d ≤ (1+e+e) * dist a b := by
  rw [dist_eq_norm,dist_eq_norm,add_mul (1+e)]
  exact (norm_le_insert' (c-d) (T (a-b))).trans (add_le_add
    ((T.toContinuousLinearMap.le_opNorm _).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg _))) h)

variable [FiniteDimensional ℝ E] [Nontrivial E] {B : LocalRectangle A U}
  {D : LeafDifferential A C} {H : C.StepCharts}

theorem StrictHolonomy.shortSecants (h : B.StrictHolonomy D H)
    (hf : LocallyLipschitz f) (h11 : C.Equation11) : B.ShortSecants := by
  intro ε hε
  obtain ⟨r,hr,ht⟩ := h
  obtain ⟨e,he,he'⟩ := tolerance hε
  obtain ⟨δ,_,hδ,_,_,hδ'⟩ := H.uniform_holonomy hf h11 U he
  refine ⟨min r δ,lt_min hr hδ,fun x y z hz hm => ?_⟩
  obtain ⟨T,hT,_,_,_,hT'⟩ := hδ' z.pt _ ((U.reach_iff _ _ _).mpr
    ⟨hm.1,hm.2.le.trans (min_le_right _ _)⟩)
  have hder := ht x y z hz (U.disk_mono _ (min_le_left _ _) hm) T hT e he
  have hs := D.normalized x z (1+e) (lt_add_of_pos_right 1 he)
  have hu := D.normalized y (B.lift y z) (1+e) (lt_add_of_pos_right 1 he)
  have hc := (B.lift_continuousAt hz).tendsto
  have hn : ∀ᶠ p : OrbitLeaf A x in 𝓝 z, dist y p.pt ≤ B.ε :=
    ((continuous_const.dist OrbitLeaf.continuous_pt).continuousAt.eventually_lt_const hz).mono
      fun _ hp => hp.le
  filter_upwards [hs,(hc.prodMap_nhds hc).eventually hu,hder,prod_mem_nhds hn hn]
    with p hp hq hd hn'
  have h₁ := hq.1
  rw [Prod.map_fst,Prod.map_snd,B.lift_pt hn'.1,B.lift_pt hn'.2,B.lift_pt hz.le] at h₁
  have h₂ := coordinate_bound hT' hd
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left hp.2 (by positivity))
  refine (h₁.trans (mul_le_mul_of_nonneg_left h₃ (by positivity))).trans ?_
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right he' dist_nonneg

variable [MeasurableSpace M] [BorelSpace M]

/-- A local derivative comparison supplies the holonomy input for all
branches, leaves and iterates of the volume argument. -/
noncomputable def StrictHolonomy.localHolonomy (h : B.StrictHolonomy D H)
    (hf : LocallyLipschitz f) (h11 : C.Equation11) (V : A.HausdorffDisks (Module.finrank ℝ E)) :
    LocalHolonomy A U V.volumes.total :=
  (B.areaBound V (h.shortSecants hf h11)).localHolonomy

end OneSided.LocalRectangle
