module

import OneSided.ExplicitClassification

/- The main independent type check uses only the splitting, differential
inequalities, rank and the explicit operator-norm formula. The actual
quotient map is required to intertwine f itself. -/

open Manifold Bundle Function Filter Topology OneSided Matrix
open scoped ContDiff

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [CompactSpace M] [ConnectedSpace M]
    {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (hf : ContMDiff I I 2 f) (hi : ContMDiff I I 2 f.symm)

include hf hi

theorem manuscriptStatement
    (split : ∀ x, IsCompl (S x) (U x))
    (stable : ∀ x v, v ∈ S x → mfderiv I I f x v ∈ S (f x))
    (unstable : ∀ x v, v ∈ U x → mfderiv I I f x v ∈ U (f x))
    (bounds : ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ q < 1 ∧ ∀ (n : ℕ) (x : M),
      (∀ v ∈ S x, ‖mfderiv I I (f^[n]) x v‖ ≤ C * q^n * ‖v‖) ∧
      (∀ v ∈ U x, ‖v‖ ≤ C * q^n * ‖mfderiv I I (f^[n]) x v‖))
    (dimS : ∀ x, 2 ≤ Module.finrank ℝ (S x))
    (rate : Tendsto (fun n : ℕ => Real.log (⨆ x,
      let L := (show AnosovSplitting I f S U from ⟨split,stable,unstable,bounds⟩).stableRestriction
        (hf.mdifferentiable (by norm_num)) (hi.mdifferentiable (by norm_num)) n x
      ‖L.toContinuousLinearMap‖ * ‖L.symm.toContinuousLinearMap‖) / (n : ℝ)) atTop (𝓝 0)) :
    (∀ O P : Set M, IsOpen O → O.Nonempty → IsOpen P → P.Nonempty →
      ∃ N : ℕ, ∀ n ≥ N, ∃ x ∈ O, f^[n] x ∈ P) ∧
    (let n := Module.finrank ℝ W
     ∃ (Δ : Type) (_ : Group Δ) (ρ : Δ →* (UnitAddTorus (Fin n) ≃ₜ UnitAddTorus (Fin n)))
       (B : (Matrix (Fin n) (Fin n) ℤ)ˣ) (r : ℝ)
       (T : UnitAddTorus (Fin n) ≃ₜ UnitAddTorus (Fin n)) (g : Orbit.Space ρ ≃ₜ Orbit.Space ρ)
       (h : M ≃ₜ Orbit.Space ρ) (q : UnitAddTorus (Fin n) → M),
       Finite Δ ∧ (∀ a t, ρ a t = t → a = 1) ∧
       (∀ a, ∃ L : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ), ∀ v, ρ a (modOne v) = modOne (L v)) ∧
       0 < r ∧ r < 1 ∧
       (∀ z : ℂ, (B.val.charpoly.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ = r ∨ 1 < ‖z‖) ∧
       (∀ v, T (modOne v) = modOne (B.val.map (Int.castRingHom ℝ) *ᵥ v)) ∧
       (∀ t, g (Orbit.mk ρ t) = Orbit.mk ρ (T t)) ∧
       (∀ x, h (f x) = g (h x)) ∧
       IsCoveringMap q ∧ Surjective q ∧
       (∀ x, Nat.card {t // q t = x} = Nat.card Δ) ∧
       (∀ t, h (q t) = Orbit.mk ρ t) ∧ (∀ t, q (T t) = f (q t))) := by
  have A : AnosovSplitting I f S U := ⟨split,stable,unstable,bounds⟩
  obtain ⟨hm,hc⟩ := A.theoremA_explicit hf hi dimS rate
  exact ⟨fun O P ho o hP p ↦ eventually_atTop.mp (hm O P ho o hP p), hc⟩

example (A : AnosovSplitting I f S U) (dimS : ∀ x, 2 ≤ Module.finrank ℝ (S x))
    (L : ∀ (n : ℕ) (x : M), S x ≃L[ℝ] S (f^[n] x))
    (hL : ∀ n x (v : S x), (L n x v).val = mfderiv I I (f^[n]) x v.val)
    (rate : Tendsto (fun n : ℕ => Real.log (⨆ x, ‖(L n x).toContinuousLinearMap‖ *
      ‖(L n x).symm.toContinuousLinearMap‖) / (n : ℝ)) atTop (𝓝 0)) :
    (∃ x, f x = x) ∧ (∀ O : Set M, IsOpen O → O.Nonempty →
      ∃ N : ℕ, ∀ n ≥ N, ∃ p ∈ O, minimalPeriod f p = n) := by
  have h := (A.derivative_formula_iff (hf.mdifferentiable (by norm_num))
    (hi.mdifferentiable (by norm_num)) L hL).mp rate
  obtain ⟨_,hp,_,hb⟩ := A.stable_dynamics hf hi h
    (fun x ↦ lt_of_lt_of_le (by decide) (dimS x))
  exact ⟨hb.fixed_left,hp⟩

#check AnosovSplitting.theoremA
#check AnosovSplitting.theoremA_explicit
#check AnosovSplitting.theoremA_unstable
#check AnosovSplitting.theoremA_of_liminf
#check AnosovSplitting.fundamental_lattice
#print OneSided.AnosovSplitting
#print OneSided.stableSpace.Equation11
#print OneSided.TorusClassification
#print axioms manuscriptStatement
#print axioms AnosovSplitting.theoremA
#print axioms AnosovSplitting.theoremA_explicit
#print axioms AnosovSplitting.theoremA_unstable
#print axioms AnosovSplitting.theoremA_of_liminf
#print axioms AnosovSplitting.fundamental_virtually_nilpotent
#print axioms AnosovSplitting.fundamental_lattice
#print axioms AnosovSplitting.classification_stable_line
#print axioms AnosovSplitting.equation11_iff_pointwise_liminf
#print axioms AnosovSplitting.equation11_iff_local_lengths
#print axioms AnosovSplitting.stable_dynamics
#print axioms TorusClassification.integer_spectrum
#print axioms BundleMetric.equation11_iff
#print axioms OneSided.growthTheorem
#print axioms OneSided.discreteRepresentation
#print axioms OneSided.malcevCompletion
