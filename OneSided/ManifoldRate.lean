module

public import OneSided.ManifoldStable
public import OneSided.Stretch
public import OneSided.StableHolder

/-!
# Translating a one-sided Riemannian rate into the coordinate rate

For the forward implication the image of the horizontal space need
only consist of stable vectors. No identification of the entire stable
bundle is assumed. For the converse, a uniform lower bound on the chart
differentials and surjectivity suffice.
-/

@[expose] public section
open Manifold Filter Topology Function Bundle Set

namespace OneSided.BlockCharts.HolderChords

variable {W H M E V : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [CompactSpace M] [Nonempty M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : M ≃ₜ M} {B : BlockCharts f E V}
    {J : M → M → E ≃ₗᵢ[ℝ] E} (G : B.HolderChords J) (m : B.HorizontalMetric)
    (hf : MDifferentiable I I f) (hc : ∀ x, MDifferentiableAt 𝓘(ℝ, E × V) I (B.φ x) 0)
    (hm : B.HorizontalNorm I)

include G m hf hc hm

theorem zeroRate_of_stable (h : StableRate I f) : B.ZeroRate := by
  let D := G.settings m
  apply (B.equation11_iff J D.regular).mp
  apply D.derivative.equation11_iff_stretch.mpr
  intro ε he
  filter_upwards [h ε he] with n hn
  intro x u v
  have hu := hn x _ (B.stable_horizontal hf hc hm x u) _ (B.stable_horizontal hf hc hm x v)
  rw [B.tangent_horizontal hf hc,B.tangent_horizontal hf hc,hm,hm,hm,hm] at hu
  exact hu

theorem stableRate_iff (hs : ∀ x, Surjective (B.tangent I x))
    {K : ℝ} (hb : ∀ x v, ‖v‖ ≤ K * ‖B.tangent I x v‖) :
    StableRate I f ↔ B.ZeroRate := by
  refine ⟨G.zeroRate_of_stable m hf hc hm,fun h => ?_⟩
  let D := G.settings m
  have h11 : D.derivative.Equation11 := (B.equation11_iff J D.regular).mpr h
  intro ε he
  filter_upwards [D.derivative.equation11_iff_stretch.mp h11 ε he] with n hn
  intro x
  rw [B.stableVectors_eq hf hc hm hs hb x]
  rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
  rw [B.tangent_horizontal hf hc,B.tangent_horizontal hf hc,hm,hm,hm,hm]
  exact hn x u v

end OneSided.BlockCharts.HolderChords
