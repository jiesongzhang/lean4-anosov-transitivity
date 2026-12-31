module

public import OneSided.TangentMetric
public import OneSided.RiemannianHorizontal

/-!
# Surjectivity of the chart derivative from local lifting

A linear functional vanishing on the derivative also vanishes to first
order on every sufficiently small lift. Apply this to the quotient by
the derivative range. As the target of the extended chart has unique
derivatives, the quotient map must be zero. In particular, no equality
of dimensions is needed as an assumption.
-/

@[expose] public section

open Bundle Function Manifold Topology Filter Metric Module Set Asymptotics
open scoped ContDiff NNReal

namespace OneSided

variable {W H M E V : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A bound on the norm of lifts suffices for surjectivity. Neither a
continuous selection nor injectivity of the original map is needed. -/
theorem onto_of_lifts [FiniteDimensional ℝ E] {c : E → W} {L : E →L[ℝ] W} {S : Set W}
    (hc : HasFDerivAt c L 0) (hu : UniqueDiffWithinAt ℝ S (c 0))
    {K : ℝ} (hK : 0 < K)
    (hl : ∀ᶠ y in 𝓝[S] (c 0), ∃ z, c z = y ∧ ‖z‖ ≤ K * dist y (c 0)) :
    Surjective L := by
  let R := LinearMap.range L.toLinearMap
  have : IsClosed (R : Set W) := R.isClosed_of_finiteDimensional
  let Q := R.mkQL
  have hQL : Q.comp L = 0 := by
    ext z
    exact (Submodule.Quotient.mk_eq_zero R).mpr ⟨z,rfl⟩
  have hq := Q.hasFDerivAt.comp 0 hc
  rw [hQL] at hq
  have hd : HasFDerivWithinAt Q (0 : W →L[ℝ] W ⧸ R) S (c 0) := by
    rw [hasFDerivWithinAt_iff_isLittleO,isLittleO_iff]
    intro ε hε
    obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp (hq.isLittleO.def (div_pos hε hK))
    filter_upwards [hl,nhdsWithin_le_nhds (ball_mem_nhds (c 0) (div_pos hr hK))] with y hy hy'
    obtain ⟨z,rfl,hz⟩ := hy
    have hz' : dist z 0 < r := by
      rw [dist_zero_right]
      exact hz.trans_lt ((mul_comm _ _).trans_lt ((lt_div_iff₀ hK).mp (mem_ball.mp hy')))
    have he := h hz'
    simp only [Function.comp_apply,zero_apply,sub_zero] at he ⊢
    rw [dist_eq_norm] at hz
    exact he.trans ((mul_le_mul_of_nonneg_left hz (div_pos hε hK).le).trans_eq
      (by rw [← mul_assoc,div_mul_cancel₀ _ hK.ne']))
  have hz : Q = 0 := hu.eq Q.hasFDerivAt.hasFDerivWithinAt hd
  intro y
  have hy : Q y = 0 := by rw [hz]; rfl
  exact (Submodule.Quotient.mk_eq_zero R).mp hy

variable [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsManifold I 1 M] [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]

namespace MetricSpeed

set_option backward.isDefEq.respectTransparency false in
/-- The manifold analogue holds on manifolds with corners. -/
theorem tangent_onto [FiniteDimensional ℝ E] {p : E → M}
    (hp : MDifferentiableAt 𝓘(ℝ,E) I p 0)
    {K : ℝ} (hK : 0 < K)
    (hl : ∀ᶠ y in 𝓝 (p 0), ∃ z, p z = y ∧ ‖z‖ ≤ K * dist (p 0) y) :
    Surjective (mfderiv 𝓘(ℝ,E) I p 0) := by
  let a := p 0
  let C := extChartAt I a
  let c := C ∘ p
  have hx : a ∈ (chartAt H a).source := by simp
  have hc : DifferentiableAt ℝ c 0 :=
    mdifferentiableAt_iff_differentiableAt.mp ((mdifferentiableAt_extChartAt hx).comp 0 hp)
  have hu : UniqueDiffWithinAt ℝ (range I) (c 0) := I.uniqueDiffOn _ (mem_range_self _)
  obtain ⟨D,hD,he⟩ := eventually_riemannianEDist_le_edist_extChartAt I a
  have ht : Tendsto C.symm (𝓝[range I] (C a)) (𝓝 a) := by
    simpa [C] using (continuousAt_extChartAt_symm (I := I) a).continuousWithinAt
      (s := range I) |>.tendsto
  have hD' := NNReal.coe_pos.mpr hD
  have hs : Surjective (fderiv ℝ c 0) := by
    apply onto_of_lifts hc.hasFDerivAt hu (mul_pos hK hD')
    change ∀ᶠ y in 𝓝[range I] (C a), _
    filter_upwards [ht.eventually hl,ht.eventually he,extChartAt_target_mem_nhdsWithin a]
      with y hy hy' hy''
    obtain ⟨z,hz,hz'⟩ := hy
    have hcy := C.right_inv hy''
    refine ⟨z,(congrArg C hz).trans hcy,hz'.trans ?_⟩
    rw [← IsRiemannianManifold.out] at hy'
    have hb := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (edist_ne_top _ _)) hy'
    rw [ENNReal.toReal_mul,ENNReal.coe_toReal,← dist_edist,← dist_edist,hcy,dist_comm (C a)] at hb
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hb hK.le
  intro v
  obtain ⟨z,hz⟩ := hs (mfderiv% (extChartAt I a) a v)
  refine ⟨z,?_⟩
  have ha : mfderiv 𝓘(ℝ,E) 𝓘(ℝ,W) c 0 =
      mfderiv% (extChartAt I a) a ∘L mfderiv 𝓘(ℝ,E) I p 0 :=
    mfderiv_comp 0 (mdifferentiableAt_extChartAt hx) hp
  have hb : fderiv ℝ c 0 z = mfderiv% (extChartAt I a) a (mfderiv 𝓘(ℝ,E) I p 0 z) := by
    rw [mfderiv_eq_fderiv] at ha
    exact congr($ha z)
  have hg := hb.symm.trans hz
  rw [← TangentBundle.continuousLinearMapAt_trivializationAt hx] at hg
  let T := trivializationAt W (TangentSpace I) a
  have hi : Injective (T.continuousLinearMapAt ℝ a) :=
    LeftInverse.injective (f := T.continuousLinearMapAt ℝ a) (g := T.symmL ℝ a)
      (T.symmL_continuousLinearMapAt (FiberBundle.mem_baseSet_trivializationAt' a))
  exact hi hg

end MetricSpeed

namespace BlockCharts

variable [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {f : M ≃ₜ M} (B : BlockCharts f E V)
    (hc : ∀ x, MDifferentiableAt 𝓘(ℝ,E × V) I (B.φ x) 0)

include hc

theorem tangent_onto (x : M) : Surjective (B.tangent I x) := by
  have hs : Surjective (mfderiv 𝓘(ℝ,E × V) I (B.φ x) 0) := by
    apply MetricSpeed.tangent_onto (hc x) B.posB
    rw [B.center]
    filter_upwards [ball_mem_nhds x B.pos] with y hy
    exact B.lift x y (mem_ball'.mp hy)
  exact (tangentSpaceCast I (B.φ x 0) x).surjective.comp hs

/-- The dimensions agree whenever the chart derivative is also bounded below. -/
theorem dimension_of_lower [Nonempty M] {K : ℝ}
    (hb : ∀ x v, ‖v‖ ≤ K * ‖B.tangent I x v‖) :
    finrank ℝ E + finrank ℝ V = finrank ℝ W := by
  obtain ⟨x⟩ := ‹Nonempty M›
  let L : E × V →ₗ[ℝ] W := (mfderiv 𝓘(ℝ,E × V) I (B.φ x) 0).toLinearMap
  have hi : Injective L := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    have he : B.tangent I x v = 0 := hv
    have h := hb x v
    rw [he,norm_zero,mul_zero] at h
    exact norm_eq_zero.mp (le_antisymm h (norm_nonneg v))
  exact finrank_prod.symm.trans (LinearEquiv.ofBijective L ⟨hi,B.tangent_onto hc x⟩).finrank_eq

end BlockCharts
namespace BlockCharts

variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℝ S] [FiniteDimensional ℝ S]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [CompactSpace M] [Nonempty M] {f : M ≃ₜ M}

/-- The local product chart has exactly the dimension of the ambient manifold. -/
theorem dimension (B : BlockCharts f S V)
    (hc : ∀ x, MDifferentiableAt 𝓘(ℝ,S × V) I (B.φ x) 0)
    (m : B.UniformHorizontalMetric) :
    finrank ℝ S + finrank ℝ V = finrank ℝ W := by
  obtain ⟨_,_,hb⟩ := B.tangent_lower hc m
  exact B.dimension_of_lower hc hb

end BlockCharts
end OneSided
