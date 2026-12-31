module

public import OneSided.UnstableRegularCentered
public import OneSided.UnstableRegularFrames
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# C¹ holonomy in fixed charts and the uniform Jacobian limit
-/

@[expose] public section
noncomputable section
open Function Filter Set Topology
open scoped ContDiff
namespace OneSided.UnstableRegular

open scoped OneSided.OrbitLeaf

/-- A holonomy in centered normalized coordinates is a local C¹ diffeomorphism.
Both differential bounds and the absolute Jacobian condition are at the
center. They hold for every choice of center in the product boxes. -/
def RegularGerm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (H : E → E) (ε : ℝ) : Prop :=
  H 0 = 0 ∧ ContDiffAt ℝ 1 H 0 ∧ ‖fderiv ℝ H 0‖ ≤ 2 ∧
    dist |(fderiv ℝ H 0).det| 1 < ε ∧
    ∃ e : OpenPartialHomeomorph E E, (e : E → E) = H ∧ 0 ∈ e.source ∧
      0 ∈ e.target ∧ ContDiffAt ℝ 1 e.symm 0 ∧ ‖fderiv ℝ e.symm 0‖ ≤ 2

lemma germ_of_derivative {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : E → E} {T : E ≃L[ℝ] E} {ε : ℝ}
    (h₀ : H 0 = 0) (hc : ContDiffAt ℝ 1 H 0)
    (ht : HasStrictFDerivAt H T.toContinuousLinearMap 0)
    (hn : ‖T.toContinuousLinearMap‖ ≤ 2) (hi : ‖T.symm.toContinuousLinearMap‖ ≤ 2)
    (hj : dist |T.toContinuousLinearMap.det| 1 < ε) : RegularGerm H ε := by
  let _ := FiniteDimensional.completeSpace ℝ E
  let e := hc.toOpenPartialHomeomorph H ht.hasFDerivAt one_ne_zero
  have hs : 0 ∈ e.source := hc.mem_toOpenPartialHomeomorph_source ht.hasFDerivAt one_ne_zero
  have he : e 0 = 0 := h₀
  have hy : (0 : E) ∈ e.target := he ▸ e.map_source hs
  have hx : e.symm 0 = 0 := by simpa only [he] using e.left_inv hs
  unfold RegularGerm
  rw [ht.hasFDerivAt.fderiv]
  refine ⟨h₀,hc,hn,hj,e,rfl,hs,hy,?_,?_⟩
  · have hg := hc.to_localInverse ht.hasFDerivAt one_ne_zero
    rw [h₀] at hg
    exact hg
  · have ht' : HasStrictFDerivAt e T.toContinuousLinearMap (e.symm 0) := by rwa [hx]
    rw [(e.hasStrictFDerivAt_symm hy ht').hasFDerivAt.fderiv]
    exact hi

variable {M E : Type} [MetricSpace M] [CompactSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    {f : M ≃ₜ M} {N : ℕ} {C : Cocycle (⇑f) E}
    {H : C.StepCharts} {A : PathAtlas (power f N)} {U : PathAtlas (power f N).symm}
    {D : LeafDifferential A C} {B : LocalRectangle A U} (K : TangentAtlas D)

def RegularBrackets (B : LocalRectangle A U) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ x y (z : OrbitLeaf A x),
    dist y z.pt < B.ε → B.meet y z.pt ∈ U.disk z.pt r → RegularGerm (hol K B y z) ε

theorem regular_brackets [Nontrivial E] (h : B.StrictHolonomy D H)
    (hf : LocallyLipschitz f) (h₁₁ : C.Equation11) : RegularBrackets K B := by
  intro ε hε
  obtain ⟨r,hr,hh⟩ := centered_uniform K h hf h₁₁ hε
  obtain ⟨s,hs,ht⟩ := B.eventually_short (half_pos hr)
  refine ⟨min r s,lt_min hr hs,fun x y z hz hu => ?_⟩
  obtain ⟨T,hT,hn,hi,hj⟩ := hh x y z hz (U.disk_mono _ (min_le_left _ _) hu)
  refine germ_of_derivative ?_ ?_ hT hn hi hj
  · rw [hol,comp_apply,comp_apply,(K.frames x).center]
    let w := B.lift y z
    have h₀ := (K.chart y w).left_inv (K.tangent y w).1
    rw [(K.frames y).center] at h₀
    exact h₀
  · apply smooth_in_charts (K.frames x) (K.frames y)
    filter_upwards [ht x y z hz (U.disk_mono _ (min_le_right _ _) hu),
      (continuous_const.dist OrbitLeaf.continuous_pt).continuousAt.eventually_lt_const hz]
      with p hp hp'
    rw [B.lift_pt hp'.le] at hp
    obtain ⟨ha,hb⟩ := (U.reach_iff _ _ _).mp hp
    obtain ⟨L,hL,_⟩ := hh x y p hp' ⟨ha,hb.trans_lt (half_lt_self hr)⟩
    exact ⟨B.lift_continuousAt hp',L.toContinuousLinearMap,hL⟩

end OneSided.UnstableRegular
