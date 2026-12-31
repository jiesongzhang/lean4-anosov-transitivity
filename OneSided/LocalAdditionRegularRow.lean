module

public import OneSided.LocalAdditionCentered

/-!
# Uniform local control of the horizontal row

The two-frame C² expression gives a local Lipschitz estimate with
exponent one for the entire spatial derivative. Projecting to the
horizontal component only decreases the bound.
-/

@[expose] public section
noncomputable section
open Manifold Bundle Function Filter Set Topology
open scoped ContDiff
namespace OneSided.LocalAddition

namespace Family.Valid
variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H} [I.Boundaryless]
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {L : ∀ x : M, M → TangentSpace I x}
    {T : Type} [MetricSpace T]
    {A : Family M W (E × V) T} {f : M ≃ₜ M} {p q : T}

theorem step_agree (h : A.Valid I L) (hpq : f (A.projBase p) = A.projBase q) :
    ∀ᶠ t : (T × T) × E × V in 𝓝 ((p,q),0),
      h.centered.coord I L t.1.2 (f (h.centered.φ t.1.1 t.2)) =
      (A.d q).ψ I L (A.projBase t.1.2) (f ((A.d p).φ I (A.projBase t.1.1) t.2)) := by
  let b := ((p,q),(0 : E × V))
  let F (t : (T × T) × E × V) := f (h.centered.φ t.1.1 t.2)
  have hc : ContinuousAt F b := f.continuous.continuousAt.comp
    (f := fun t : (T × T) × E × V => h.centered.φ t.1.1 t.2) (x := b)
    ((h.centered.cont p).comp (f := fun t : (T × T) × E × V => (t.1.1,t.2)) (x := b)
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousAt)
  have hs : F b ∈ (extChartAt I (A.d q).a).source := by
    change f (h.centered.φ p 0) ∈ _
    rw [h.centered.center]
    exact hpq.symm ▸ (h.good q).source
  filter_upwards [hc.eventually ((isOpen_extChartAt_source (A.d q).a).eventually_mem hs),
    ((continuous_fst.comp continuous_fst).tendsto b).eventually (A.fixed p),
    ((continuous_snd.comp continuous_fst).tendsto b).eventually (A.fixed q)] with t ht hp hq
  have hw : F t ∈ (extChartAt I (A.d t.1.2).a).source := by rw [show A.d t.1.2 = _ from hq]; exact ht
  rw [h.coord_eq t.1.2 hw]
  change (A.d t.1.2).ψ I L (A.projBase t.1.2) (f ((A.d t.1.1).φ I (A.projBase t.1.1) t.2)) = _
  rw [show A.d t.1.1 = _ from hp,show A.d t.1.2 = _ from hq]

theorem step_lipschitz [CompleteSpace (E × V)] (h : A.Valid I L)
    (hf : ContMDiff I I 2 f) (hpq : f (A.projBase p) = A.projBase q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t : (T × T) × E × V in 𝓝 ((p,q),0),
      ‖h.centered.stepDerivative I L f t.1.1 t.1.2 t.2 -
        h.centered.stepDerivative I L f t.1.1 t.1.2 0‖ ≤ K * ‖t.2‖ := by
  have hp := (h.good p).step_parametric (h.good q) h.regular hf hpq
  exact (hp.pullback («π» := Prod.map A.projBase A.projBase)
    (g := fun t : T × T => h.centered.coord I L t.2 ∘ f ∘ h.centered.φ t.1)
    (q := (p,q)) (A.proj.prodMap A.proj).continuousAt (h.step_agree hpq)).lipschitz

theorem regularRow [CompleteSpace (E × V)] (h : A.Valid I L)
    (hf : ContMDiff I I 2 f) : h.centered.RegularRow I L f := by
  intro p q hpq
  obtain ⟨K,hK,hs⟩ := h.step_lipschitz hf (p := p) (q := q) hpq
  refine ⟨K,1,hK,zero_lt_one,?_⟩
  filter_upwards [hs] with t ht _
  rw [Real.rpow_one,← ContinuousLinearMap.comp_sub]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ E V)).trans ht)

end Family.Valid
end OneSided.LocalAddition
