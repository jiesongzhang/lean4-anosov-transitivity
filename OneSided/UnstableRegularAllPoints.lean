module

public import OneSided.UnstableRegularIsometry

/-!
# All plaque tangent maps identify the full stable distribution
-/

@[expose] public section
noncomputable section
open Manifold Bundle Function Filter Set Topology
open scoped ContDiff
namespace OneSided.UnstableRegular

open scoped OneSided.OrbitLeaf
open BlockCharts

variable {M E V : Type} [MetricSpace M] [CompactSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : M ≃ₜ M} {N : ℕ} {B : BlockCharts f E V} {C : Cocycle (⇑f) E}
    {A : PathAtlas (power f N)} {D : LeafDifferential A C}
    (K : TangentAtlas D)
variable {W H : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [ChartedSpace H M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    {S : ∀ x : M, Submodule ℝ (TangentSpace I x)}

variable {K}

theorem Immersed.derivative (h : Immersed I S K) {x : M} (z : OrbitLeaf A x) {t : E}
    (ht : t ∈ (K.chart x z).source) :
    ∃ e : E ≃L[ℝ] S (plaque K z t), ∀ v : E,
      mfderiv 𝓘(ℝ,E) I (plaque K z) t v = (e v : TangentSpace I (plaque K z t)) := by
  let Z := K.chart x z t
  let g := (K.chart x Z).symm ∘ K.chart x z
  have h₀ : g t = 0 := by
    have he := (K.chart x Z).left_inv (K.tangent x Z).1
    rw [(K.frames x).center] at he
    exact he
  have he : plaque K Z ∘ g =ᶠ[𝓝 t] plaque K z := by
    filter_upwards [((K.chart x z).continuousAt ht).eventually
      ((K.chart x Z).eventually_right_inverse ((K.frames x).center_target Z))] with u hu
    simp only [comp_apply,plaque,g,hu]
  obtain ⟨hs,e,he'⟩ := h x Z
  let T := (K.frames x).A z t
  have hg : HasMFDerivAt 𝓘(ℝ,E) 𝓘(ℝ,E) g t T.toContinuousLinearMap :=
    hasMFDerivAt_iff_hasFDerivAt.mpr ((K.frames x).transition z t ht).hasFDerivAt
  have hd := (hs.contMDiffAt ((K.chart x Z).open_source.mem_nhds
    (K.tangent x Z).1)).mdifferentiableAt one_ne_zero
  refine ⟨T.trans e.toContinuousLinearEquiv,fun v => ?_⟩
  have h₁ := mfderiv_comp_apply_of_eq t hd hg.mdifferentiableAt h₀ v
  rw [hg.mfderiv,he.mfderiv_eq (I := 𝓘(ℝ,E)) (I' := I)] at h₁
  exact h₁.trans (he' (T v))

end OneSided.UnstableRegular
