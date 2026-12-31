module

public import OneSided.AtlasTests
public import OneSided.UnstableRegularJacobian

/-!
# The normalized holonomy derivative in the two centered leaf charts
-/

@[expose] public section
noncomputable section
open Function Filter Set Topology
open scoped ContDiff
namespace OneSided.UnstableRegular

open scoped OneSided.OrbitLeaf

variable {M E : Type} [MetricSpace M] [CompactSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    {f : M ≃ₜ M} {N : ℕ} {C : Cocycle (⇑f) E}
    {H : C.StepCharts} {A : PathAtlas (power f N)} {U : PathAtlas (power f N).symm}
    {D : LeafDifferential A C} {B : LocalRectangle A U} (K : TangentAtlas D)

def hol (B : LocalRectangle A U) {x : M} (y : M) (z : OrbitLeaf A x) : E → E :=
  (K.chart y (B.lift y z)).symm ∘ B.lift y ∘ K.chart x z

omit [FiniteDimensional ℝ E] in
lemma centered {x y : M} {z : OrbitLeaf A x} {T : E ≃L[ℝ] E}
    (hz : dist y z.pt < B.ε)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ p : OrbitLeaf A x × OrbitLeaf A x in 𝓝 (z,z),
      ‖D.coord (B.meet y z.pt) (B.meet y p.1.pt) - D.coord (B.meet y z.pt) (B.meet y p.2.pt) -
        T (D.coord z.pt p.1.pt - D.coord z.pt p.2.pt)‖ ≤
        ε * ‖D.coord z.pt p.1.pt - D.coord z.pt p.2.pt‖) :
    HasStrictFDerivAt (hol K B y z) T.toContinuousLinearMap 0 := by
  let c := K.chart x z
  let w := B.lift y z
  let d := K.chart y w
  let P := B.lift y ∘ c
  have hc : D.TangentChart z c := K.tangent x z
  have hd : D.TangentChart w d := K.tangent y w
  have hp : Tendsto P (𝓝 0) (𝓝 w) := (B.lift_continuousAt hz).tendsto.comp hc.tendsto
  have he : P 0 = w := by rw [show P 0 = B.lift y (c 0) from rfl,hc.2.1]
  have ht : w ∈ d.target := (K.frames y).center_target w
  have h₀ : d.symm w = 0 := by rw [← hd.2.1,d.left_inv hd.1]
  have hu : ∀ᶠ t in 𝓝 (0 : E), dist y (c t).pt ≤ B.ε :=
    (((tendsto_const_nhds (x := y)).dist
      (OrbitLeaf.continuous_pt.continuousAt.tendsto.comp hc.tendsto)).eventually_lt_const hz).mono
      fun _ ht => ht.le
  have hs : HasStrictFDerivAt (fun u => D.coord w.pt (P u).pt)
      T.toContinuousLinearMap 0 := by
    apply strict_through_chords (T := T.toContinuousLinearMap) hc.2.2
    intro ε hε
    filter_upwards [(hc.tendsto.prodMap_nhds hc.tendsto).eventually (h ε hε),prod_mem_nhds hu hu]
      with t ht hh
    simp only [P,w,comp_apply,B.lift_pt hz.le,B.lift_pt hh.1,B.lift_pt hh.2]
    exact ht
  change HasStrictFDerivAt (d.symm ∘ P) T.toContinuousLinearMap 0
  refine HasStrictFDerivAt.of_comp_of_leftInverse
    (f := fun u => D.coord w.pt (d u).pt) (f' := ContinuousLinearMap.id ℝ E)
    (f'symm := ContinuousLinearMap.id ℝ E) ?_ ?_ hs ?_ (fun _ => rfl)
  · rw [ContinuousAt,comp_apply,he]; exact (d.symm.continuousAt ht).tendsto.comp hp
  · rw [comp_apply,he,h₀]; exact hd.2.2
  · filter_upwards [hp.eventually (d.eventually_right_inverse ht)] with u hu
    simp only [comp_apply,hu]

variable [Nontrivial E]

theorem centered_uniform (h : B.StrictHolonomy D H) (hf : LocallyLipschitz f)
    (h₁₁ : C.Equation11) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ x y (z : OrbitLeaf A x), dist y z.pt < B.ε →
      B.meet y z.pt ∈ U.disk z.pt r →
      ∃ T : E ≃L[ℝ] E, HasStrictFDerivAt (hol K B y z) T.toContinuousLinearMap 0 ∧
        ‖T.toContinuousLinearMap‖ ≤ 2 ∧ ‖T.symm.toContinuousLinearMap‖ ≤ 2 ∧
        dist |T.toContinuousLinearMap.det| 1 < ε := by
  obtain ⟨s,hs,ht⟩ := h
  obtain ⟨δ,hδ,hδ',hd⟩ := jacobian_near E hε
  obtain ⟨r,q,hr,_,_,hh⟩ := H.uniform_holonomy hf h₁₁ U hδ
  refine ⟨min s r,lt_min hs hr,fun x y z hz hu => ?_⟩
  obtain ⟨T,hT,hb,_,hi,hn⟩ := hh z.pt _ ((U.reach_iff _ _ _).mpr
    ⟨hu.1,hu.2.le.trans (min_le_right _ _)⟩)
  have h₂ := hb 0
  rw [H.approx_zero,pow_zero,mul_one] at h₂
  have h₃ : ‖T.toContinuousLinearMap‖ ≤ 2 := hn.trans (by linarith only [hδ'])
  exact ⟨T,centered K hz (ht x y z hz (U.disk_mono _ (min_le_left _ _) hu) T hT),
    h₃,hi,hd _ _ h₂ h₃⟩

end OneSided.UnstableRegular
