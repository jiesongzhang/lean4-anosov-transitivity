module

public import OneSided.BundleMetricJordanTangent

/-!
# Descending a hyperbolic splitting to the quotient

The tangent frame is isometric for the flat metric, so the constants
and exponential rate can be used without losses.
-/

@[expose] public section
noncomputable section
open Manifold Function Set Filter Topology Bundle
open scoped ContDiff
namespace OneSided.FlatTorus

variable {W X : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [MetricSpace X] [ChartedSpace W X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,W) x)]
    {f : X ≃ₜ X} {L : W ≃L[ℝ] W} {S U : Submodule ℝ W}

local notation "I" => 𝓘(ℝ,W)

def LiftBounds (L : W ≃L[ℝ] W) (S U : Submodule ℝ W) : Prop :=
  ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ r < 1 ∧ ∀ n : ℕ,
    (∀ v ∈ S, ‖(L^n) v‖ ≤ C * r^n * ‖v‖) ∧
    (∀ v ∈ U, ‖v‖ ≤ C * r^n * ‖(L^n) v‖)

theorem invariant_of_map
    (h : ∀ n : ℕ, S.map ((L ^ n : W ≃L[ℝ] W) : W →ₗ[ℝ] W) = S) :
    ∀ v ∈ S, L v ∈ S := by
  intro v hv
  have he : S.map (L : W →ₗ[ℝ] W) = S := by simpa using h 1
  exact he ▸ Submodule.mem_map_of_mem hv

theorem TranslationAtlas.splitting [AddCommGroup X] {q : W → X} (Q : TranslationAtlas q)
    (h : Semiconj q L f)
    (hn : ∀ x : X, ∀ v : TangentSpace I x, ‖v‖ = ‖tangentSpaceCastModel I x v‖)
    (hs : IsCompl S U) (hS : ∀ v ∈ S, L v ∈ S)
    (hU : ∀ v ∈ U, L v ∈ U) (hb : LiftBounds L S U) :
    AnosovSplitting I f (fiber S) (fiber U) := by
  refine ⟨fiber_compl hs,?_,?_,?_⟩
  · intro x v hv
    rw [mem_fiber,Q.tangent h]
    exact hS _ (mem_fiber.mp hv)
  · intro x v hv
    rw [mem_fiber,Q.tangent h]
    exact hU _ (mem_fiber.mp hv)
  obtain ⟨C,r,hC,hr,hr',he⟩ := hb
  refine ⟨C,r,hC,hr,hr',?_⟩
  intro n x
  constructor
  · intro v hv
    rw [hn,hn x,Q.tangent_pow h]
    exact (he n).1 _ (mem_fiber.mp hv)
  · intro v hv
    rw [hn x,hn _ (mfderiv I I (f^[n]) x v),Q.tangent_pow h]
    exact (he n).2 _ (mem_fiber.mp hv)

end OneSided.FlatTorus

