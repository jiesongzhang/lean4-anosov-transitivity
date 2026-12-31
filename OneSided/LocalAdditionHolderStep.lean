module

public import OneSided.LocalAdditionRegularRow
public import OneSided.LocalAdditionHolderParameters
public import OneSided.BundleHolderAlphaOperations

/-!
# Two-frame transitions for locally Hölder derivatives

The local additions remain smooth in their Euclidean parameters. Only
the middle factor, the dynamics in the fixed reference charts, needs
the C¹ hypothesis with locally Hölder derivative.
-/

@[expose] public section
noncomputable section
open Manifold Bundle Function Filter Set Topology
open scoped ContDiff
namespace OneSided.LocalAddition

namespace Patch.Good
variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H} [I.Boundaryless]
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {L : ∀ x : M, M → TangentSpace I x}
    {D : Patch M W Z} {y : M} {D' : Patch M W Z} {y' : M} {f : M → M}

theorem step_holder (h : D.Good I L y) (h' : D'.Good I L y')
    (hL : Regular I L) (hf : COneHolder I f) (hyy : f y = y') :
    COneHolderAt (D.stepMap D' I L f) ((D.data I y,D'.invData I y'),0) := by
  let u : StepData W Z × Z := ((D.data I y,D'.invData I y'),0)
  let F := extChartAt I D'.a ∘ f ∘ (extChartAt I D.a).symm
  let O (t : StepData W Z × Z) := D.out (t.1.1,t.2)
  have hO : ContDiffAt ℝ 2 O u :=
    h.out_smooth.comp (f := fun t : StepData W Z × Z => (t.1.1,t.2)) u
      ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
  have eO : O u = extChartAt I D.a y := h.out_center
  have hF : COneHolderAt F (O u) := by
    rw [eO]
    exact hf.inChart h.source (by rw [hyy]; exact h'.source)
  let A (t : StepData W Z × Z) := (t.1.2.1,F (O t))
  have eA : A u = (extChartAt I D'.a y',extChartAt I D'.a y') :=
    Prod.ext rfl (by simp only [A,F,comp_apply,eO,(extChartAt I D.a).left_inv h.source,hyy])
  have hB : ContDiffAt ℝ 2 (fun t : StepData W Z × Z => t.1.2.1) u :=
    (contDiffAt_fst.comp _ contDiffAt_snd).comp _ contDiffAt_fst
  have hA : COneHolderAt A u :=
    (COneHolderAt.of_two hB).prodMk (hF.comp _ (COneHolderAt.of_two hO))
  have hE : ContDiffAt ℝ 2 (expression I L D'.a) (A u) := by
    rw [eA]
    exact hL.smooth D'.a y' h'.source
  have hQ : ContDiffAt ℝ 2 (fun t : StepData W Z × Z => t.1.2.2) u :=
    (contDiffAt_snd.comp _ contDiffAt_snd).comp _ contDiffAt_fst
  exact (COneHolderAt.of_two hQ).clm_apply ((COneHolderAt.of_two hE).comp _ hA)

end Patch.Good

namespace Family.Valid
variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H} [I.Boundaryless]
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {L : ∀ x : M, M → TangentSpace I x}
    {T : Type} [MetricSpace T]
    {A : Family M W (E × V) T} {f : M ≃ₜ M} {p q : T}

theorem step_holder [CompleteSpace (E × V)] (h : A.Valid I L)
    (hf : COneHolder I f) (hpq : f (A.projBase p) = A.projBase q) :
    ∃ K α : ℝ, 0 ≤ K ∧ 0 < α ∧ ∀ᶠ t : (T × T) × E × V in 𝓝 ((p,q),0),
      ‖h.centered.stepDerivative I L f t.1.1 t.1.2 t.2 -
        h.centered.stepDerivative I L f t.1.1 t.1.2 0‖ ≤ K * ‖t.2‖ ^ α := by
  let d := Prod.map ((A.d p).data I) ((A.d q).invData I) ∘ Prod.map A.projBase A.projBase
  have hd : ContinuousAt d (p,q) :=
    ((h.good p).data.prodMap (h.good q).invData).comp
      (f := Prod.map A.projBase A.projBase) (x := (p,q)) (A.proj.prodMap A.proj).continuousAt
  have hF := (h.good p).step_holder (h.good q) h.regular hf hpq
  exact spatial_holder (f := fun t : T × T => h.centered.coord I L t.2 ∘ f ∘ h.centered.φ t.1)
    hd hF.c1 hF.deriv (h.step_agree hpq)

theorem regularRow_holder [CompleteSpace (E × V)] (h : A.Valid I L)
    (hf : COneHolder I f) : h.centered.RegularRow I L f := by
  intro p q hpq
  obtain ⟨K,α,hK,hα,hs⟩ := h.step_holder hf (p := p) (q := q) hpq
  refine ⟨K,α,hK,hα,?_⟩
  filter_upwards [hs] with t ht _
  rw [← ContinuousLinearMap.comp_sub]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ E V)).trans ht)

end Family.Valid
end OneSided.LocalAddition
