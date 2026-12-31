module

public import OneSided.SpectrumBridgePowers
public import OneSided.SpectrumBridgeTangent
public import OneSided.SpectrumBridgeIntrinsic

/-!
# Spectral rigidity with charts only on an iterate

The power used to construct a path atlas, the power used for the
differentiable chart estimates and the time scale of equation (1.1)
need not agree. We retain the original model spectrum in the conclusion.
-/

@[expose] public section

open Function Manifold Bundle MeasureTheory
namespace OneSided

open SpectrumBridge

/-- Transport coarse control without changing the projected conjugacy. -/
theorem OrbitLeaf.conjugacy_changePower {M : Type} [MetricSpace M] [CompactSpace M]
    {f g : M ≃ₜ M} {N K : ℕ} {A : PathAtlas (power f N)} (hN : 0 < N)
    (D : PathAtlas g) (hg : g = power f K) (hK : 0 < K) {x : M}
    {S : Type*} [MetricSpace S] (P : OrbitLeaf A x ≃ₜ S)
    (hP : Coarse P) (hQ : Coarse P.symm) :
    ∃ T : OrbitLeaf D x ≃ₜ S, (∀ v, (T.symm v).pt = (P.symm v).pt) ∧
      Coarse T ∧ Coarse T.symm := by
  subst g
  let e := changePower D A hK hN x
  refine ⟨e.toHomeomorph.trans P,fun _ => rfl,fun r => ?_,fun r => ?_⟩
  · obtain ⟨R,hR,h⟩ := hP r
    exact ⟨R,hR,fun u v h' => h (e u) (e v) (by rwa [e.dist_eq])⟩
  · obtain ⟨R,hR,h⟩ := hQ r
    refine ⟨R,hR,fun u v h' => ?_⟩
    change dist (e.symm (P.symm u)) (e.symm (P.symm v)) < _
    rw [e.symm.dist_eq]
    exact h _ _ h'

namespace BlockCharts.RegularCharts

variable {W H M E V : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [CompactSpace M] [ConnectedSpace M] [Nontrivial M]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [IsManifold I 1 M]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {f : M ≃ₜ M} {K : ℕ} (hK : 0 < K) {B : BlockCharts (power f K) E V}
    {J : M → M → E ≃ₗᵢ[ℝ] E}
    (hc : B.RegularCharts I) (G : B.HolderChords J)
    (hm : B.HorizontalNorm I) (hf : ContMDiff I I 1 f) (hi : ContMDiff I I 1 f.symm)
    {N : ℕ} (A : PathAtlas (power f N)) (hN : 0 < N) {x : M} (hx : f x = x)

variable {S : Type*} [Group S] [MetricSpace S] [ProperSpace S]
    [MeasurableSpace S] [BorelSpace S] [IsTopologicalGroup S] [IsIsometricSMul S S]
    {L : S ≃* S} {μ : Measure S} [μ.IsHaarMeasure] {d : ℕ} {σ : Fin d → ℂ}
    (P : OrbitLeaf A x ≃ₜ S) (hL : ∀ v, (P.symm (L v)).pt = f (P.symm v).pt)
    (hP : Coarse P) (hQ : Coarse P.symm) (seg : HasSegments S)
    (T : LogChart L μ σ) (hd : Module.finrank ℝ E = d)

include hK hc G hm hf hi A hN hx P hL hP hQ seg T hd

/-- Proposition 8.2 with differentiable charts for a single positive
power. We use nontriviality of the manifold to deduce that the stable
dimension is positive. -/
theorem one_circle_of_power
    (h : stableSpace.Equation11 (hf.mdifferentiable one_ne_zero)
      (hi.mdifferentiable one_ne_zero)) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ i, ‖σ i‖ = r := by
  have m := B.horizontal_of_tangent I hc.center hm
  let D := G.settings m
  let := B.nontrivial_horizontal G m
  have hg : power (power f K) D.iterate.N = power f (K * D.iterate.N) :=
    Homeomorph.ext (fun y => congrFun (iterate_mul (⇑f) K D.iterate.N).symm y)
  obtain ⟨Q,hq,hQ₁,hQ₂⟩ := OrbitLeaf.conjugacy_changePower hN D.A hg
    (Nat.mul_pos hK D.iterate.positive) P hP hQ
  obtain ⟨R,τ,hR,⟨U⟩,hτ⟩ := T.iterate K
  have hp : Semiconj (fun v => (P.symm v).pt) L f := hL
  have hL' (v : S) : (Q.symm (R v)).pt = (power f K) (Q.symm v).pt := by
    rw [hq,hq,hR]
    exact hp.iterate_right K v
  have hx' : power f K x = x := (show IsFixedPt (⇑f) x from hx).iterate K
  apply descend_circle hK hτ
  exact hc.one_circle G hm (hf.iterate K) (hi.iterate K) D.A D.iterate.positive hx'
    Q hL' hQ₁ hQ₂ seg U hd (h.power hf hK)

end BlockCharts.RegularCharts
end OneSided
