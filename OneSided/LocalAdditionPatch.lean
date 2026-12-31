module

public import OneSided.LocalAdditionInverse
public import OneSided.LocalAdditionLog
public import OneSided.LocalAdditionDiffeomorph

/-!
# One recentered chart and its logarithmic inverse

The reference chart and local inverse are fixed on a patch. Only the
base point and its frame vary, both continuously.
-/

@[expose] public section
noncomputable section
open Manifold Bundle Function Filter Set Topology
open scoped ContDiff
namespace OneSided.LocalAddition

structure Patch (M W Z : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] where
  a : M
  P : W × W → W
  Q : M → Z ≃L[ℝ] W

namespace Patch

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H} [I.Boundaryless]
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {L : ∀ x : M, M → TangentSpace I x} (D : Patch M W Z) {y : M}

structure Good (I : ModelWithCorners ℝ W H) [IsManifold I ∞ M]
    (L : ∀ x : M, M → TangentSpace I x) (y : M) : Prop where
  source : y ∈ (extChartAt I D.a).source
  inv : InverseAt (expression I L D.a) D.P (extChartAt I D.a y)
  frame : ContinuousAt (fun t => (D.Q t : Z →L[ℝ] W)) y

def inp (I : ModelWithCorners ℝ W H) (t : M × Z) : W × W :=
  (extChartAt I D.a t.1,D.Q t.1 t.2)

def φ (I : ModelWithCorners ℝ W H) (x : M) (z : Z) : M :=
  (extChartAt I D.a).symm (D.P (D.inp I (x,z)))

def ψ (I : ModelWithCorners ℝ W H) [IsManifold I ∞ M]
    (L : ∀ x : M, M → TangentSpace I x) (x b : M) : Z :=
  (D.Q x).symm (expression I L D.a (extChartAt I D.a x,extChartAt I D.a b))

def basis (I : ModelWithCorners ℝ W H) [IsManifold I ∞ M] (x : M) (z : Z) :
    TangentSpace I x :=
  (trivializationAt W (TangentSpace I) D.a).symmL ℝ x (D.Q x z)

variable {D}

namespace Good

omit [I.Boundaryless] in
theorem center (h : D.Good I L y) : D.φ I y 0 = y := by
  simp only [φ,inp,map_zero,h.inv.center,(extChartAt I D.a).left_inv h.source]

omit [I.Boundaryless] in
theorem inp_tendsto (h : D.Good I L y) :
    Tendsto (D.inp I) (𝓝 (y,0)) (𝓝 (extChartAt I D.a y,0)) := by
  have h₁ : ContinuousAt (fun t : M × Z => extChartAt I D.a t.1) (y,0) :=
    (chart_smooth h.source).continuousAt.comp (x := (y,0)) continuousAt_fst
  have h₂ : ContinuousAt (fun t : M × Z => (D.Q t.1 : Z →L[ℝ] W)) (y,0) :=
    h.frame.comp (x := (y,0)) continuousAt_fst
  have hc : ContinuousAt (D.inp I) (y,0) := h₁.prodMk (h₂.clm_apply continuousAt_snd)
  simpa only [inp,map_zero] using hc.tendsto

omit [I.Boundaryless] in
theorem output_tendsto (h : D.Good I L y) :
    Tendsto (D.P ∘ D.inp I) (𝓝 (y,0)) (𝓝 (extChartAt I D.a y)) := by
  simpa only [h.inv.center] using h.inv.smooth.continuousAt.tendsto.comp h.inp_tendsto

theorem continuous (h : D.Good I L y) :
    ContinuousAt (fun t : M × Z => D.φ I t.1 t.2) (y,0) := by
  rw [ContinuousAt,h.center]
  simpa only [(extChartAt I D.a).left_inv h.source] using!
    (inverse_smooth ((extChartAt I D.a).map_source h.source)).continuousAt.tendsto.comp
      h.output_tendsto

/-- The local addition is a smooth right inverse to the common
logarithm in the chosen frame. Both identities hold on a joint
neighborhood of the base point and the zero vector. -/
theorem forward (h : D.Good I L y) :
    ∀ᶠ t : M × Z in 𝓝 (y,0),
      ContMDiffAt 𝓘(ℝ,Z) I 1 (D.φ I t.1) t.2 ∧
      D.ψ I L t.1 (D.φ I t.1 t.2) = t.2 ∧
      extChartAt I D.a (D.φ I t.1 t.2) = D.P (D.inp I t) ∧
      L t.1 (D.φ I t.1 t.2) = D.basis I t.1 t.2 := by
  let e := extChartAt I D.a
  have hs := (isOpen_extChartAt_source (I := I) D.a).eventually_mem h.source
  have ht := (isOpen_extChartAt_target (I := I) D.a).eventually_mem (e.map_source h.source)
  filter_upwards [h.inp_tendsto.eventually (h.inv.smooth.eventually (by norm_num)),
    h.inp_tendsto.eventually h.inv.right,h.output_tendsto.eventually ht,
    (continuous_fst.tendsto (y,(0 : Z))).eventually hs] with t hP hR hT hS
  have he : e (D.φ I t.1 t.2) = D.P (D.inp I t) := e.right_inv hT
  have hL : expression I L D.a (e t.1,e (D.φ I t.1 t.2)) = D.Q t.1 t.2 := by
    rw [he]
    exact hR
  refine ⟨?_,?_,he,?_⟩
  · have hp : ContDiffAt ℝ 2 (fun z => D.P (e t.1,D.Q t.1 z)) t.2 :=
      hP.comp (f := fun z => (e t.1,D.Q t.1 z)) _
        (contDiffAt_const.prodMk (D.Q t.1).contDiff.contDiffAt)
    exact ((inverse_smooth hT).of_le (m := 1) (by simp)).comp
      (f := fun z => D.P (e t.1,D.Q t.1 z)) _
      (contMDiffAt_iff_contDiffAt.mpr (hp.of_le (by norm_num)))
  · exact (congrArg (D.Q t.1).symm hL).trans ((D.Q t.1).symm_apply_apply _)
  · have hw : D.φ I t.1 t.2 ∈ e.source := e.map_target hT
    rw [expression_apply L hS hw] at hL
    rw [basis,← hL,from_to hS]

omit [I.Boundaryless] in
theorem backward (h : D.Good I L y) (hL : Regular I L) :
    ∀ᶠ t : M × M in 𝓝 (y,y),
      ContMDiffAt I 𝓘(ℝ,Z) 1 (D.ψ I L t.1) t.2 ∧
      D.φ I t.1 (D.ψ I L t.1 t.2) = t.2 := by
  let e := extChartAt I D.a
  have hs := (isOpen_extChartAt_source (I := I) D.a).eventually_mem h.source
  have ht := (chart_smooth h.source).continuousAt.tendsto
  have hp := ht.prodMap_nhds ht
  filter_upwards [hp.eventually ((hL.smooth _ _ h.source).eventually (by norm_num)),
    hp.eventually h.inv.left,(continuous_snd.tendsto (y,y)).eventually hs] with t hE hP hS
  constructor
  · have he : ContMDiffAt I 𝓘(ℝ,W × W) 1 (fun x => (e t.1,e x)) t.2 :=
      contMDiffAt_const.prodMk_space ((chart_smooth hS).of_le (by simp))
    have hd : ContMDiffAt 𝓘(ℝ,W × W) 𝓘(ℝ,W) 1 (expression I L D.a) (e t.1,e t.2) :=
      contMDiffAt_iff_contDiffAt.mpr (hE.of_le (by norm_num))
    exact (contMDiffAt_iff_contDiffAt.mpr (D.Q t.1).symm.contDiff.contDiffAt).comp
      (f := fun x => expression I L D.a (e t.1,e x)) _ (hd.comp (f := fun x => (e t.1,e x)) _ he)
  · change D.P (e t.1,expression I L D.a (e t.1,e t.2)) = e t.2 at hP
    change e.symm (D.P (e t.1,D.Q t.1 ((D.Q t.1).symm
      (expression I L D.a (e t.1,e t.2))))) = t.2
    rw [(D.Q t.1).apply_symm_apply,hP,e.left_inv hS]

theorem diffeo (h : D.Good I L y) (hL : Regular I L) :
    ∀ᶠ t : M × Z in 𝓝 (y,0), IsLocalDiffeomorphAt 𝓘(ℝ,Z) I 1 (D.φ I t.1) t.2 := by
  have ht : Tendsto (fun t : M × Z => (t.1,D.φ I t.1 t.2)) (𝓝 (y,0)) (𝓝 (y,y)) := by
    simpa only [h.center] using!
      (continuousAt_fst.prodMk h.continuous).tendsto
  filter_upwards [eventually_eventually_nhds.mpr h.forward,
    ht.eventually (eventually_eventually_nhds.mpr (h.backward hL))] with t hf hg
  apply local_diffeomorph (g := D.ψ I L t.1)
  · have h' := ((continuous_const (y := t.1)).prodMk continuous_id).tendsto t.2
    exact (h'.eventually hf).mono (fun _ hz => ⟨hz.1,hz.2.1⟩)
  · have h' := ((continuous_const (y := t.1)).prodMk continuous_id).tendsto (D.φ I t.1 t.2)
    exact h'.eventually hg

end Good
end Patch
end OneSided.LocalAddition
