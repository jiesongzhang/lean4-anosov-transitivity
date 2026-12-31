module

import OneSided.ManifoldClassification
import OneSided.BundleHolderAlphaRanks
import OneSided.ExactDegree
import OneSided.DirectDistortion
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Metrizable.Uniformity

/-!
# A two-sided-in-time check of Theorem A

Use contraction by the inverse on U, and the rank at a single point.
The conclusion also spells out two-sided bounds on *every* word metric,
without using a project definition of growth or a chosen generating set.
All the hypotheses and conclusions below use Mathlib notation alone.
-/

open Manifold Bundle Filter Topology Function Matrix
open scoped ContDiff Pointwise
namespace OneSided

theorem classicalStatement :
  ∀ {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [I.Boundaryless] [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
    [IsManifold I ∞ M] [CompactSpace M] [ConnectedSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    (f : M ≃ₘ^2⟮I, I⟯ M) (S U : ∀ x : M, Submodule ℝ (TangentSpace I x)),
    (∀ x, IsCompl (S x) (U x)) →
    (∀ x v, v ∈ S x → mfderiv I I f x v ∈ S (f x)) →
    (∀ x v, v ∈ U x → mfderiv I I f x v ∈ U (f x)) →
    (∃ C q : ℝ, 0 < C ∧ 0 < q ∧ q < 1 ∧ ∀ (n : ℕ) (x : M),
      (∀ v ∈ S x, ‖mfderiv I I (f^[n]) x v‖ ≤ C * q^n * ‖v‖) ∧
      (∀ v ∈ U x, ‖mfderiv I I (f.symm^[n]) x v‖ ≤ C * q^n * ‖v‖)) →
    (∃ x, 2 ≤ Module.finrank ℝ (S x)) →
    Tendsto (fun n : ℕ => Real.log (⨆ x : M,
      ‖(mfderiv I I (f^[n]) x).comp (S x).subtypeL‖ *
      ‖(mfderiv I I (f.symm^[n]) (f^[n] x)).comp (S (f^[n] x)).subtypeL‖) /
        (n : ℝ)) atTop (𝓝 0) →
    (∀ x : M, Group.FG (FundamentalGroup M x) ∧
      ∀ L : Set (FundamentalGroup M x), Subgroup.closure L = ⊤ → L.Finite →
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ,
          let ball := (insert 1 (L ∪ L⁻¹)) ^ n
          ball.Finite ∧ c * (1 + (n : ℝ)) ^ Module.finrank ℝ W ≤ (ball.ncard : ℝ) ∧
            (ball.ncard : ℝ) ≤ C * (1 + (n : ℝ)) ^ Module.finrank ℝ W) ∧
    (∀ O P : Set M, IsOpen O → O.Nonempty → IsOpen P → P.Nonempty →
      ∃ N : ℕ, ∀ n ≥ N, ∃ x ∈ O, f^[n] x ∈ P) ∧
    (let m := Module.finrank ℝ W
     let proj : (Fin m → ℝ) → UnitAddTorus (Fin m) := fun v i ↦ (v i : UnitAddCircle)
     ∃ (Δ : Type) (_ : Group Δ) (ρ : Δ →* (UnitAddTorus (Fin m) ≃ₜ UnitAddTorus (Fin m)))
       (B : (Matrix (Fin m) (Fin m) ℤ)ˣ) (r : ℝ)
       (T : UnitAddTorus (Fin m) ≃ₜ UnitAddTorus (Fin m)) (p : UnitAddTorus (Fin m) → M),
       Finite Δ ∧ (∀ a t, ρ a t = t → a = 1) ∧
       (∀ a, ∃ L : (Fin m → ℝ) ≃ᵃ[ℝ] (Fin m → ℝ), ∀ v, ρ a (proj v) = proj (L v)) ∧
       0 < r ∧ r < 1 ∧
       (∀ z : ℂ, (B.val.charpoly.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ = r ∨ 1 < ‖z‖) ∧
       (∀ x : M, let χ := B.val.charpoly.map (Int.castRingHom ℂ);
                  (χ.roots.filter (fun z => ‖z‖ < 1)).card = Module.finrank ℝ (S x) ∧
                  (χ.roots.filter (fun z => 1 < ‖z‖)).card = Module.finrank ℝ (U x)) ∧
       (∀ v, T (proj v) = proj (B.val.map (Int.castRingHom ℝ) *ᵥ v)) ∧
       IsCoveringMap p ∧ Surjective p ∧
       (∀ x, Nat.card {t // p t = x} = Nat.card Δ) ∧
       (∀ s t, p s = p t ↔ ∃ a, ρ a t = s) ∧
       (∀ t, p (T t) = f (p t))) := by
  intro W H M _ _ _ _ I _ _ _ _ _ _ _ _ _ f S U split stable unstable bounds rank rate
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  let g := f.toHomeomorph
  have hf : ContMDiff I I 2 g := f.contMDiff
  have hi : ContMDiff I I 2 g.symm := f.symm.contMDiff
  have df := hf.mdifferentiable (by norm_num)
  have di := hi.mdifferentiable (by norm_num)
  have A : AnosovSplitting I g S U := by
    obtain ⟨C,q,hC,hq,hq',h⟩ := bounds
    refine ⟨split,stable,unstable,C,q,hC,hq,hq',fun n x => ⟨(h n x).1,?_⟩⟩
    intro v hv
    have hv' := AnosovSplitting.maps_iterate (S := U) df unstable n x v hv
    have hback := (h n (g^[n] x)).2 _ hv'
    have he : g.symm^[n] ∘ g^[n] = id := funext (power g n).left_inv
    have heq : ‖mfderiv I I (g.symm^[n] ∘ g^[n]) x v‖ =
        ‖mfderiv I I (g.symm^[n]) (g^[n] x) (mfderiv I I (g^[n]) x v)‖ := by
      rw [mfderiv_comp_apply x (BlockCharts.mdiff_iterate I di n _)
        (BlockCharts.mdiff_iterate I df n _)]
    rw [he,mfderiv_id] at heq
    exact heq.le.trans hback
  obtain ⟨o,ho⟩ := rank
  have dimS : ∀ x, 2 ≤ Module.finrank ℝ (S x) :=
    fun x => le_trans ho (A.constant_ranks_c1 (hf.of_le one_le_two) (hi.of_le one_le_two) o x).1.le
  have hrate := (A.direct_equation11_iff df di).mp rate
  refine ⟨?_,manifoldTheorem f S U split stable unstable A.bounds dimS rate⟩
  intro x
  refine ⟨((A.fundamental_growth_degree hf hi dimS hrate x _).mpr le_rfl).1,?_⟩
  exact fun L hL hs => A.fundamental_growth_bounds hf hi dimS hrate x hL hs

#print axioms classicalStatement

end OneSided
