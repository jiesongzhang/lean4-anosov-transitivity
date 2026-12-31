module

public import OneSided.LocalAdditionJoint

/-!
# A two-frame transition formula

Use only the two fixed manifold charts and the matrices of the
varying frames as auxiliary data. In these variables the full chart
transition across the dynamics is C².
-/

@[expose] public section
noncomputable section
open Manifold Bundle Function Filter Set Topology
open scoped ContDiff
namespace OneSided.LocalAddition

namespace Patch
variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H} [I.Boundaryless]
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {L : ∀ x : M, M → TangentSpace I x}
    {D : Patch M W Z} {y : M} {D' : Patch M W Z} {y' : M} {f : M → M}

abbrev StepData (W Z : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] :=
  (W × (Z →L[ℝ] W)) × (W × (W →L[ℝ] Z))

def stepMap (D D' : Patch M W Z) (I : ModelWithCorners ℝ W H) [IsManifold I ∞ M]
    (L : ∀ x : M, M → TangentSpace I x) (f : M → M) (t : StepData W Z × Z) : Z :=
  t.1.2.2 (expression I L D'.a (t.1.2.1,
    (extChartAt I D'.a ∘ f ∘ (extChartAt I D.a).symm) (D.out (t.1.1,t.2))))

namespace Good

theorem step_smooth (h : D.Good I L y) (h' : D'.Good I L y')
    (hL : Regular I L) (hf : ContMDiff I I 2 f) (hyy : f y = y') :
    ContDiffAt ℝ 2 (D.stepMap D' I L f) ((D.data I y,D'.invData I y'),0) := by
  let u : StepData W Z × Z := ((D.data I y,D'.invData I y'),0)
  let F := extChartAt I D'.a ∘ f ∘ (extChartAt I D.a).symm
  let O (t : StepData W Z × Z) := D.out (t.1.1,t.2)
  have hO : ContDiffAt ℝ 2 O u :=
    h.out_smooth.comp (f := fun t : StepData W Z × Z => (t.1.1,t.2)) u
      ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
  have eO : O u = extChartAt I D.a y := h.out_center
  have hF : ContDiffAt ℝ 2 F (O u) := by
    rw [eO]
    exact transition_map hf h.source (by rw [hyy]; exact h'.source)
  let A (t : StepData W Z × Z) := (t.1.2.1,F (O t))
  have eA : A u = (extChartAt I D'.a y',extChartAt I D'.a y') :=
    Prod.ext rfl (by simp only [A,F,comp_apply,eO,(extChartAt I D.a).left_inv h.source,hyy])
  have hA : ContDiffAt ℝ 2 A u :=
    ((contDiffAt_fst.comp _ contDiffAt_snd).comp _ contDiffAt_fst).prodMk (hF.comp _ hO)
  have hE : ContDiffAt ℝ 2 (expression I L D'.a) (A u) := by
    rw [eA]
    exact hL.smooth D'.a y' h'.source
  have hQ : ContDiffAt ℝ 2 (fun t : StepData W Z × Z => t.1.2.2) u :=
    (contDiffAt_snd.comp _ contDiffAt_snd).comp _ contDiffAt_fst
  exact hQ.clm_apply (hE.comp _ hA)

theorem step_parametric [CompleteSpace Z] (h : D.Good I L y) (h' : D'.Good I L y')
    (hL : Regular I L) (hf : ContMDiff I I 2 f) (hyy : f y = y') :
    Parametric (fun t : M × M => D'.ψ I L t.2 ∘ f ∘ D.φ I t.1)
      (Prod.map (D.data I) (D'.invData I)) (D.stepMap D' I L f) (y,y') :=
  ⟨h.data.prodMap h'.invData,h.step_smooth h' hL hf hyy,Eventually.of_forall fun _ => rfl⟩

end Good
end Patch
end OneSided.LocalAddition
