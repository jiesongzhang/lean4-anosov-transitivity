module

public import OneSided.ProductCoverContinuation
public import OneSided.ProductCoverHoles
public import OneSided.LocalCriterion

/-!
# Verifying the radial tests of §7 from the local data of §§4–6

At rescaling time zero one uses the original smooth realization.
The measurable slide is obtained on the entire source disk by
extending the compact graph. The volume comparison applies there
uniformly, so in particular no subdisk can cover the test ball.
-/

@[expose] public section

open Function Filter Set Metric Topology MeasureTheory
open OneSided.LiftedProduct
open scoped OneSided.OrbitLeaf
namespace OneSided.ProductCover

variable {M : Type} [MetricSpace M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M]

section Disk

variable {g : M ≃ₜ M} {A : PathAtlas g} {U : PathAtlas g.symm}
  {y v : M} {δ r ρ ε : ℝ} {j : ℕ} {F : OrbitLeaf A y → OrbitLeaf A v}

theorem noCover (hole : ∀ a b : M, ∀ s ⊆ A.disk a δ, ¬ DiskSlide A U s (A.disk b ρ))
    (hr : r < δ) (hF : DiskMap A U r j ε F) {x : OrbitLeaf A y} {u : ℝ}
    (hsub : closedBall x u ⊆ closedBall (OrbitLeaf.center A y) r) :
    ¬ (patch F x u).covers ρ := by
  rintro ⟨q,hq⟩
  change OrbitLeaf A v at q
  let s := closedBall (OrbitLeaf.center A y) r
  let a : s → M := fun z => z.val.pt
  let b : s → M := fun z => (F z.val).pt
  have hs : IsCompact s := isCompact_closedBall _ _
  let _ : CompactSpace s := isCompact_iff_compactSpace.mp hs
  have ha : Continuous a := OrbitLeaf.continuous_pt.comp continuous_subtype_val
  have hi : Injective a := fun _ _ he => Subtype.ext (OrbitLeaf.ext he)
  have hb : Continuous b := OrbitLeaf.continuous_pt.comp
    (continuousOn_iff_continuous_domRestrict.mp hF.continuous)
  obtain ⟨T,hT,he⟩ := (ha.isClosedEmbedding hi).measurableEmbedding.exists_measurable_extend
    hb.measurable (fun w => ⟨w⟩)
  have he' (z : s) : T (a z) = b z := congrFun he z
  have hsrc : range a ⊆ A.disk y δ := by
    rintro _ ⟨z,rfl⟩
    exact ⟨z.val.stable,(dist_comm (OrbitLeaf.center A y) z.val).trans_lt
      ((mem_closedBall.mp z.property).trans_lt hr)⟩
  obtain ⟨L,hL⟩ := hs.bddAbove_image ((continuous_id.dist
    (continuous_const (y := OrbitLeaf.center A v))).comp_continuousOn hF.continuous)
  apply hole y q.pt _ hsrc
  refine ⟨T,U.H^j * ε,⟨(isCompact_range ha).measurableSet,hT,⟨y,δ,hsrc⟩,⟨v,L+1,?_⟩,?_⟩,?_⟩
  · rintro _ ⟨z,rfl⟩
    rw [he']
    have hd : dist (F z.val) (OrbitLeaf.center A v) ≤ L := hL ⟨z.val,z.property,rfl⟩
    exact ⟨(F z.val).stable,(dist_comm (OrbitLeaf.center A v) _).trans_lt
      (hd.trans_lt (lt_add_one _))⟩
  · rintro _ ⟨z,rfl⟩
    rw [he']
    apply (U.reach_iff _ _ _).mp
    have hh := U.pull_reach j (hF.legs z.val z.property)
    have h := (show LeftInverse (⇑g) (⇑g.symm) from g.right_inv).iterate j
    change Reach _ _ _ (g^[j] _) (g^[j] _) at hh
    rwa [h,h] at hh
  · intro w hw
    let w' : OrbitLeaf A v := ⟨w,A.trans q.stable hw.1⟩
    have hw' : w' ∈ ball q ρ := mem_ball.mpr ((dist_comm _ _).trans_lt hw.2)
    obtain ⟨z,hz,hz'⟩ := hq hw'
    let z' : s := ⟨z,hsub hz⟩
    exact ⟨a z',⟨z',rfl⟩,(he' z').trans (congrArg OrbitLeaf.pt hz')⟩

end Disk

variable [ConnectedSpace M] [Nontrivial M]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {f : M ≃ₜ M} {N : ℕ} {A : PathAtlas (power f N)} {U : PathAtlas (power f N).symm}
  {C : Cocycle (⇑f) E} (S : DiskScales C A U)

/-- The constants are those of the smooth tests, enlarged uniformly. -/
noncomputable def charts :
    CoverCharts (Module.finrank ℝ E) (fun j => C.envelope (N*j)) where
  A := max 1 S.budget
  H := S.H
  ρ := S.ρ
  c := 1/4
  tail := A.window/2
  A_pos := zero_lt_one.trans_le (le_max_left _ _)
  H_ge := A.H_ge.trans S.A_le
  ρ_pos := S.ρ_pos
  c_pos := by norm_num
  c_le := le_rfl
  tail_pos := half_pos A.window_pos
  dim := Module.finrank_pos
  lower j := C.envelope_lower (N*j)
  upper j := C.block_ceiling N j (le_max_right _ _)

omit [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M] [MeasurableSpace E] [BorelSpace E] in
theorem cost_le : S.cost ≤ (charts S).A := (le_max_left _ _).trans (le_max_right _ _)

omit [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M] [BorelSpace E] in
theorem derivative_bounds (a : RescaledPatch S) (W : a.Realization)
    {w : OrbitLeaf A a.y} (hw : w ∈ closedBall a.x a.u) :
    distortion (W.disk.T w) ≤ (charts S).A * C.envelope (N*a.j) ^ 2 ∧
    ‖(W.disk.T w).symm.toContinuousLinearMap‖ ≤ (charts S).A * S.H ^ (2*a.j) := by
  let L := a.sourceBlock w
  let R := a.targetBlock w
  let B := a.atShortLeg w (W.disk.T w)
  have hT : W.disk.T w = (L.symm.trans B).trans R := by
    ext x
    simp only [ContinuousLinearEquiv.trans_apply,L,B,R,RescaledPatch.atShortLeg,
      ContinuousLinearEquiv.apply_symm_apply]
  obtain ⟨hb,hf,hb',hf'⟩ := a.long_bounds w
  obtain ⟨hm,hm'⟩ := W.short w hw
  have hD := zero_le_one.trans (C.envelope_lower (N*a.j))
  have hA := (charts S).A_pos.le
  have hH := S.H_pos
  rw [hT]
  constructor
  · have h₁ := (distortion_trans L.symm B).trans (mul_le_mul hb (hm.trans (cost_le S))
      (zero_le_one.trans (distortion_ge_one _)) hD)
    apply (distortion_trans _ R).trans
    exact (mul_le_mul h₁ hf (zero_le_one.trans (distortion_ge_one _))
      (mul_nonneg hD hA)).trans (by ring_nf; exact le_rfl)
  · have h₁ := (L.toContinuousLinearMap.opNorm_comp_le B.symm.toContinuousLinearMap).trans
      (mul_le_mul hb' (hm'.trans (cost_le S)) (norm_nonneg _) (by positivity))
    apply ((L.symm.trans B).symm.toContinuousLinearMap.opNorm_comp_le
      R.symm.toContinuousLinearMap).trans
    apply (mul_le_mul h₁ (hf'.trans (pow_le_pow_right₀ (A.H_ge.trans S.A_le) (Nat.sub_le _ _)))
      (norm_nonneg _) (by positivity)).trans
    rw [two_mul,pow_add]
    exact le_of_eq (by ring)

omit [MeasurableSpace M] [BorelSpace M] [ConnectedSpace M] in
theorem original_energy (ok : S.SmoothTests) {y v : M} {r : ℝ} {j : ℕ}
    {F : OrbitLeaf A y → OrbitLeaf A v} (hr : 0 < r) (hr' : r < min 1 (S.margin/2))
    (hδ : r ≤ S.factor * S.δ 0) (hj : 0 < j) (hF : DiskMap A U r j S.ε F)
    (x : OrbitLeaf A y) (hx : x ∈ closedBall (OrbitLeaf.center A y) r)
    (u : ℝ) (hu : 0 < u) (hu' : u ≤ r)
    (hsub : closedBall x u ⊆ closedBall (OrbitLeaf.center A y) r) :
    EnergyData (Module.finrank ℝ E) (charts S).A ((charts S).A * C.envelope (N*j)^2)
      (2 + (charts S).A * S.H^(2*j) / u) S.ρ (patch F x u).core (patch F x u).full := by
  let a : RescaledPatch S :=
    ⟨y,v,r,j,F,hr,hr',hF,0,hj,x,hx,0,u,hu,hsub,by
      intro w hw
      rw [OrbitLeaf.back_zero,OrbitLeaf.back_zero]
      exact closedBall_subset_closedBall (hu'.trans hδ) hw⟩
  obtain ⟨W⟩ := ok a
  have agrees : EqOn W.extension F (closedBall x u) := by
    intro w hw
    rw [W.agrees hw]
    exact OrbitLeaf.back_zero _ _ _
  have sub := closedBall_subset_closedBall (x := x) (half_le_self hu.le)
  change EnergyData _ _ _ _ _ (F '' closedBall x (u/2)) (F '' closedBall x u)
  erw [EqOn.image_eq (agrees.symm.mono sub),EqOn.image_eq agrees.symm]
  apply EnergyData.enlarge _ (cost_le S)
  apply W.disk.energyData W.estimates
  · exact fun _ hw => (derivative_bounds S a W hw).1
  · exact fun _ hw => add_le_add le_rfl (div_le_div_of_nonneg_right
      (derivative_bounds S a W hw).2 hu.le)

variable (hb : FixedScale A.toOrbitRates U.toOrbitRates) {μ : Measure M}
  (D : DiskMeasure A μ) (J : LocalHolonomy A U μ)

include D J hb in
theorem tests_of_smooth (ok : S.SmoothTests) (h : C.Equation11) :
    Nonempty (Tests A U (charts S)) := by
  have hm : Mixing (power f N) := by
    let leaves := ((S.system hb D J ok).slides.inputs C hb).geometry
    apply leaves.W.brackets.mixing_of_transitive
    exact leaves.W.brackets.transitive_or_repeller.resolve_right
      (fun ⟨P⟩ => (no_repeller_of_eq11 C leaves h).false P)
  obtain ⟨δ,hδ,hole⟩ := holes D J hb hm S.ρ_pos
  obtain ⟨r,hr,hr'⟩ := exists_between (lt_min (lt_min zero_lt_one (half_pos S.margin_pos))
    (lt_min (mul_pos S.factor_pos (S.δ_pos 0)) hδ))
  have hm' := hr'.trans_le (min_le_left _ _)
  have ht := hr'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hv := hr'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨⟨S.rect,r,hr,(hm'.trans_le (min_le_left _ _)).le,ht.le.trans (S.δ_window 0),
    S.ε,S.ε_pos,?_,S.U_le,S.A_le,le_rfl,?_⟩⟩
  · exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  · intro y v j F hj hF x hx u hu hu' hsub
    exact ⟨noCover hole hv hF hsub,original_energy S ok hr hm' ht.le hj hF x hx u hu hu' hsub⟩

include D J hb in
/-- Uniform quantitative endpoint transport, with no continuation,
holonomy path, or lift hypothesis. -/
theorem quantitative_of_smooth (ok : S.SmoothTests) (h : C.Equation11) :
    ∃ r : ℝ, 0 < r ∧ Quantitative A U r := by
  obtain ⟨P⟩ := tests_of_smooth S hb D J ok h
  exact ⟨P.r,P.pos,P.quantitative ((C.subexp_of_eq11 h).iterate N)⟩

end OneSided.ProductCover
