module

public import OneSided.UnstableRegularSystems
public import OneSided.BundleHolderAlphaDerivative

/-!
# Inverse coordinate derivatives and the local chain rule
-/

@[expose] public section
noncomputable section
open Manifold Bundle Function Filter Set Topology
open scoped ContDiff
namespace OneSided.UnstableRegular

open BundleHolder

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H} [I.Boundaryless]
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {g : M ≃ₜ M} {a b x y : M}

def chartMap (I : ModelWithCorners ℝ W H) (g : M → M) (a b : M) : W → W :=
  extChartAt I b ∘ g ∘ (extChartAt I a).symm

omit [I.Boundaryless] in
lemma chartMap_at (g : M → M) (ha : y ∈ domain I a) (b : M) :
    chartMap I g a b (extChartAt I a y) = extChartAt I b (g y) := by
  simp only [chartMap,comp_apply,(extChartAt I a).left_inv (domain_iff.mp ha)]

lemma near_chart (ha : y ∈ domain I a) (hb : g.symm y ∈ domain I b) :
    ∀ᶠ u in 𝓝 (extChartAt I a y),
      ∃ z ∈ domain I a, g.symm z ∈ domain I b ∧ extChartAt I a z = u := by
  have he := domain_iff.mp ha
  have ht := (extChartAt I a).map_source he
  have hc : ContinuousAt (g.symm ∘ (extChartAt I a).symm) (extChartAt I a y) :=
    g.symm.continuous.continuousAt.comp (LocalAddition.inverse_smooth ht).continuousAt
  have hh : (g.symm ∘ (extChartAt I a).symm) (extChartAt I a y) ∈ domain I b := by
    rwa [comp_apply,(extChartAt I a).left_inv he]
  filter_upwards [(isOpen_extChartAt_target (I := I) a).eventually_mem ht,
    hc.eventually (domain_near hh)] with u hu hv
  exact ⟨_,domain_iff.mpr ((extChartAt I a).map_target hu),hv,(extChartAt I a).right_inv hu⟩

def Fwd (I : ModelWithCorners ℝ W H) (g : M ≃ₜ M) (a b : M) : W → (W →L[ℝ] W) :=
  fderiv ℝ (chartMap I g b a) ∘ chartMap I g.symm a b

def Back (I : ModelWithCorners ℝ W H) (g : M ≃ₜ M) (a b : M) : W → (W →L[ℝ] W) :=
  fderiv ℝ (chartMap I g.symm a b)

lemma chart_step_calc (hg : ContMDiff I I 2 g) (hi : ContMDiff I I 2 g.symm)
    (ha : y ∈ domain I a) (hb : g.symm y ∈ domain I b) :
    let u := extChartAt I a y
    ContDiffAt ℝ 1 (Fwd I g a b) u ∧
    ContDiffAt ℝ 2 (chartMap I g.symm a b) u ∧ Fwd I g a b u * Back I g a b u = 1 := by
  intro u
  let γ := chartMap I g.symm a b
  let δ := chartMap I g b a
  have hγ : ContDiffAt ℝ 2 γ u := LocalAddition.transition_map hi (domain_iff.mp ha) (domain_iff.mp hb)
  have hδ : ContDiffAt ℝ 2 δ (γ u) := by
    rw [show γ u = extChartAt I b (g.symm y) from chartMap_at _ ha _]
    exact LocalAddition.transition_map hg (domain_iff.mp hb)
      (by rw [g.apply_symm_apply]; exact domain_iff.mp ha)
  refine ⟨(hδ.fderiv_right (m := 1) (by norm_num)).comp _ (hγ.of_le one_le_two),hγ,?_⟩
  have hh : δ ∘ γ =ᶠ[𝓝 u] id := by
    filter_upwards [near_chart ha hb] with t ht
    obtain ⟨z,hz,hw,rfl⟩ := ht
    dsimp only [comp_apply,id,δ,γ]
    rw [chartMap_at _ hz,chartMap_at _ hw,g.apply_symm_apply]
  have h := (hδ.differentiableAt (by norm_num)).hasFDerivAt.comp u
    (hγ.differentiableAt (by norm_num)).hasFDerivAt
  exact (h.congr_of_eventuallyEq hh.symm).unique (hasFDerivAt_id u)

lemma fwd_at (hg : ContMDiff I I 2 g) (hx : x ∈ domain I b) (hy : g x ∈ domain I a) :
    Fwd I g a b (extChartAt I a (g x)) = derivative I g b a x := by
  rw [Fwd,comp_apply,chartMap_at _ hy,g.symm_apply_apply]
  exact (derivative_eq_coord (COneHolder.of_two hg) hx hy).symm

end OneSided.UnstableRegular
