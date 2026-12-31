module

public import OneSided.RootCount

/-! Verify the two multiplicity counts for every time-one integer model. -/

open Manifold Bundle Module Matrix OneSided
open scoped ContDiff

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [ConnectedSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    {n : ℕ} {Δ : Type} [Group Δ] {r : ℝ}

example (A : AnosovSplitting I f S U)
    (hf : ContMDiff I I 2 f) (hi : ContMDiff I I 2 f.symm)
    (C : TorusClassification f n Δ r) (B : (Matrix (Fin n) (Fin n) ℤ)ˣ)
    (hB : ∀ v, C.toral (modOne v) = modOne (B.val.map (Int.castRingHom ℝ) *ᵥ v)) (x : M) :
    let p := B.val.charpoly.map (Int.castRingHom ℂ)
    (p.roots.filter (fun z => ‖z‖ < 1)).card = finrank ℝ (S x) ∧
    (p.roots.filter (fun z => 1 < ‖z‖)).card = finrank ℝ (U x) :=
  A.model_root_count (COneHolder.of_two hf) (hi.mdifferentiable (by norm_num)) C B hB x

#print axioms RootCount.eigenform
#print axioms RootCount.contracting_root
#print axioms RootCount.expanding_root
#print axioms RootCount.factorization
#print axioms RootCount.count_roots
#print axioms TorusClassification.charpoly_of_toral
#print axioms AnosovSplitting.model_root_count
