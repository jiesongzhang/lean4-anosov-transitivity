module

public import OneSided.SpectrumBridgeStability
public import OneSided.SpectrumBridgeGraphs
public import OneSided.RegularCharts
public import OneSided.RiemannianRate

/-!
# Comparison for the distortion of the actual stable derivative

We realize the normalized differentiable dynamics on the orbit leaf
carried by any path atlas for a positive power. In particular, a model
conjugacy need only intertwine the maps after projection to the base.
The finite-time function used below is exactly that in (1.1).
-/

@[expose] public section

open Manifold Function Bundle MeasureTheory
open scoped OneSided.OrbitLeaf
namespace OneSided

namespace SpectrumBridge.LiftedLeaf

variable {M E : Type} [MetricSpace M] [CompactSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E]
    {f : M ≃ₜ M} {N : ℕ} {A : PathAtlas (power f N)} {x : M} {C : Cocycle (⇑f) E}

theorem intertwines {S : Type*} [TopologicalSpace S]
    (D : LiftedLeaf C (OrbitLeaf A x)) (hp : D.p = OrbitLeaf.pt)
    (P : OrbitLeaf A x ≃ₜ S) {L : S → S}
    (hL : ∀ v, (P.symm (L v)).pt = f (P.symm v).pt) : Semiconj P D.F L := by
  intro u
  apply P.symm.injective
  rw [P.symm_apply_apply]
  apply OrbitLeaf.ext
  rw [hL,P.symm_apply_apply]
  have h := D.projects u
  rw [hp] at h
  exact h

end SpectrumBridge.LiftedLeaf

namespace BlockCharts.RegularCharts

open SpectrumBridge

variable {W H M E V : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [CompactSpace M] [ConnectedSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [IsManifold I 1 M]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {f : M ≃ₜ M} {B : BlockCharts f E V} {J : M → M → E ≃ₗᵢ[ℝ] E}
    (hc : B.RegularCharts I) (G : B.HolderChords J)
    (hm : B.HorizontalNorm I) (hf : ContMDiff I I 1 f) (hi : ContMDiff I I 1 f.symm)
    {N : ℕ} (A : PathAtlas (power f N)) (hN : 0 < N) {x : M} (hx : f x = x)

include hc G hm hf hi A hN hx

/-- The frame cocycle on the orbit leaf computes the original Riemannian
distortion at every time, with no loss of a multiplicative constant. -/
theorem lifted [MeasurableSpace E] [BorelSpace E] :
    ∃ (C : Cocycle (⇑f) E) (D : LiftedLeaf C (OrbitLeaf A x)),
      D.p = OrbitLeaf.pt ∧
      C.Ks = stableSpace.Ks (hf.mdifferentiable one_ne_zero) (hi.mdifferentiable one_ne_zero) := by
  have m := B.horizontal_of_tangent I hc.center hm
  have ht := hc.strict hf ((G.settings m).uniform_horizontal G)
  obtain ⟨C,D,hp,he⟩ := G.lifted m ht A hN hx
  refine ⟨C,D,hp,?_⟩
  funext n
  unfold Cocycle.Ks stableSpace.Ks
  apply iSup_congr
  intro y
  exact (he n y).trans (G.distortion_eq m (hc.dimension G hm)
    (hf.mdifferentiable one_ne_zero) (hi.mdifferentiable one_ne_zero)
    (fun z => (hc.center z).mdifferentiableAt one_ne_zero) n y).symm

variable [Nontrivial E] {S : Type*} [Group S] [MetricSpace S] [ProperSpace S]
    [MeasurableSpace S] [BorelSpace S] [IsTopologicalGroup S] [IsIsometricSMul S S]
    {L : S ≃* S} {μ : Measure S} [μ.IsHaarMeasure] {d : ℕ} {σ : Fin d → ℂ}
    (P : OrbitLeaf A x ≃ₜ S) (hL : ∀ v, (P.symm (L v)).pt = f (P.symm v).pt)
    (hP : Coarse P) (hQ : Coarse P.symm) (seg : HasSegments S)
    (T : LogChart L μ σ) (hd : Module.finrank ℝ E = d)

include P hL hP hQ seg T hd

/-- Proposition 8.2's comparison, for a model leaf conjugacy and the
finite-time Riemannian stable distortion function. -/
theorem comparison (j : Fin d) (hj : ‖σ j‖ < 1) (hmax : ∀ i, ‖σ i‖ ≤ ‖σ j‖) :
    Nonempty (ModelComparison S
      (stableSpace.Ks (hf.mdifferentiable one_ne_zero) (hi.mdifferentiable one_ne_zero))
      (fun i => Real.log ‖σ i‖⁻¹) (Real.log ‖σ j‖⁻¹)) := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  obtain ⟨C,D,hp,hK⟩ := hc.lifted G hm hf hi A hN hx
  rw [← hK]
  exact D.comparison P (D.intertwines hp P hL) hP hQ seg T hd j hj hmax

/-- Equation (1.1) forces all roots of the logarithmic model to lie
on a single strictly contracting circle. Both strict contraction and
the normalization of the comparison are derived here. -/
theorem one_circle
    (h : stableSpace.Equation11 (hf.mdifferentiable one_ne_zero)
      (hi.mdifferentiable one_ne_zero)) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ i, ‖σ i‖ = r := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  obtain ⟨C,D,hp,hK⟩ := hc.lifted G hm hf hi A hN hx
  have hconj := D.intertwines hp P hL
  have hst := T.stable (D.contraction P hconj)
  have h11 : C.Equation11 := by
    unfold Cocycle.Equation11
    rw [hK]
    exact h
  have hdim : 0 < d := hd ▸ Module.finrank_pos (R := ℝ) (M := E)
  let j : Fin d := ⟨0,hdim⟩
  exact ⟨‖σ j‖,T.positive j,hst j,fun i => D.equal_moduli P hconj hP hQ seg T hd h11 hst i j⟩

end BlockCharts.RegularCharts
end OneSided
