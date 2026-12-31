module

public import OneSided.BundleHolderLineForward
public import OneSided.BundleHolderLineInverse
public import OneSided.BundleHolderLineContraction

/-!
# Classification on the full torus in codimension one

The time-one diffeomorphism is conjugate to a hyperbolic unimodular
matrix on the standard torus whenever one stable or unstable fiber is a
line. This includes all nontrivial manifolds of dimension at most three.
The group theorem remains a separate input in this module.
-/

@[expose] public section
open Manifold Bundle Function Module Matrix Filter Topology
open scoped ContDiff
namespace OneSided.AnosovSplitting

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [ConnectedSpace M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (A : AnosovSplitting I f S U)
    (hf : COneHolder I f) (hi : MDifferentiable I I f.symm)

local notation "d" => finrank ℝ W

include A hf hi

/-- The two actual contracting subspaces of any model recover both ranks. -/
theorem model_subspaces {n : ℕ} {Δ : Type} [Group Δ] {r : ℝ}
    (C : TorusClassification f n Δ r) (x : M) :
    ∃ P Q : Submodule ℝ (RealCoords n), IsCompl P Q ∧
      (∀ v, v ∈ P ↔ Tendsto (fun i : ℕ => C.lift^[i] v) atTop (𝓝 0)) ∧
      (∀ v, v ∈ Q ↔ Tendsto (fun i : ℕ => C.lift.symm^[i] v) atTop (𝓝 0)) ∧
      finrank ℝ P = finrank ℝ (S x) ∧ finrank ℝ Q = finrank ℝ (U x) :=
  ⟨TorusLine.bounded C.lift,TorusLine.bounded C.lift.symm,TorusLine.complementary C.hyperbolic,
    TorusLine.bounded_iff_tendsto C.hyperbolic,TorusLine.backward_bounded_iff_tendsto C.hyperbolic,
    A.model_ranks hf hi C x⟩

theorem torus_of_unstable_line (x : M) (hx : finrank ℝ (U x) = 1)
    (growth : GrowthTheorem) :
    Mixing f ∧ ∃ (H : M ≃ₜ StandardTorus d) (T : StandardTorus d ≃ₜ StandardTorus d)
      (B : (Matrix (Fin d) (Fin d) ℤ)ˣ) (r : ℝ), 1 < r ∧
      (∀ y, H (f y) = T (H y)) ∧
      (∀ v, T (modOne v) = modOne (B.val.map (Int.castRingHom ℝ) *ᵥ v)) ∧
      (∀ z : ℂ, (B.val.charpoly.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ = r ∨ ‖z‖ < 1) := by
  have R := A.reverse (hf.c1.mdifferentiable one_ne_zero) hi
  obtain ⟨hm,H,T,B,r,hr,hr',he,hT,hB⟩ :=
    R.torus_of_stable_line (hf.inverse hi) (hf.c1.mdifferentiable one_ne_zero) x hx growth
  refine ⟨Mixing.of_inverse hm,H,T.symm,B⁻¹,r⁻¹,(one_lt_inv₀ hr).mpr hr',?_,
    TorusLine.inverse_toral B hT,?_⟩
  · intro y
    apply T.injective
    rw [T.apply_symm_apply,← he,f.symm_apply_apply]
  · intro z hz
    obtain ⟨hn,hz'⟩ := TorusLine.inverse_root B hz
    rcases hB _ hz' with ha|ha
    · left
      rw [← ha,norm_inv,inv_inv]
    · right
      rw [norm_inv] at ha
      exact (one_lt_inv₀ (norm_pos_iff.mpr hn)).mp ha

theorem torus_of_codimension_one (x : M)
    (hx : finrank ℝ (S x) = 1 ∨ finrank ℝ (U x) = 1) (growth : GrowthTheorem) :
    Mixing f ∧ ∃ (H : M ≃ₜ StandardTorus d) (T : StandardTorus d ≃ₜ StandardTorus d)
      (B : (Matrix (Fin d) (Fin d) ℤ)ˣ),
      (∀ y, H (f y) = T (H y)) ∧
      (∀ v, T (modOne v) = modOne (B.val.map (Int.castRingHom ℝ) *ᵥ v)) ∧
      (∀ z : ℂ, (B.val.charpoly.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ ≠ 1) := by
  rcases hx with hx|hx
  · obtain ⟨hm,H,T,B,r,_,hr,he,hT,hB⟩ := A.torus_of_stable_line hf hi x hx growth
    refine ⟨hm,H,T,B,he,hT,fun z hz => ?_⟩
    rcases hB _ hz with ha|ha
    · exact ha.trans_lt hr |>.ne
    · exact ha.ne'
  · obtain ⟨hm,H,T,B,r,hr,he,hT,hB⟩ := A.torus_of_unstable_line hf hi x hx growth
    refine ⟨hm,H,T,B,he,hT,fun z hz => ?_⟩
    rcases hB _ hz with ha|ha
    · exact (hr.trans_eq ha.symm).ne'
    · exact ha.ne

theorem torus_of_dimension_le_three [Nontrivial M] (hd : d ≤ 3) (growth : GrowthTheorem) :
    Mixing f ∧ ∃ (H : M ≃ₜ StandardTorus d) (T : StandardTorus d ≃ₜ StandardTorus d)
      (B : (Matrix (Fin d) (Fin d) ℤ)ˣ),
      (∀ y, H (f y) = T (H y)) ∧
      (∀ v, T (modOne v) = modOne (B.val.map (Int.castRingHom ℝ) *ᵥ v)) ∧
      (∀ z : ℂ, (B.val.charpoly.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ ≠ 1) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  have hm := (Submodule.finrank_add_eq_of_isCompl (A.split x)).trans
    (tangentSpaceCastModel I x).toLinearEquiv.finrank_eq
  obtain ⟨hs,hu⟩ := A.ranks_pos hf.c1 (hf.inverse hi).c1 x
  exact A.torus_of_codimension_one hf hi x (by omega) growth

end OneSided.AnosovSplitting
