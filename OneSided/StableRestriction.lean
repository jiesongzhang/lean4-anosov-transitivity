module

public import OneSided.ManifoldStable
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Topology.Algebra.Module.Equiv.Submodule

/-!
# Restricting the actual derivative to the stable subspaces

Define stability by decay of forward tangent iterates, with no chart or
splitting data. Shifting the starting time preserves the property.
For a diffeomorphism this gives linear equivalences of the subspaces.
-/

@[expose] public section

open Bundle Filter Function Manifold Topology Set

namespace OneSided

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] (I : ModelWithCorners ℝ W H)
    [MetricSpace M] [ChartedSpace H M] [RiemannianBundle (fun x : M => TangentSpace I x)]

def stableSpace (f : M ≃ₜ M) (x : M) : Submodule ℝ (TangentSpace I x) where
  carrier := stableVectors I f x
  zero_mem' := by
    change Tendsto (fun n : ℕ => ‖mfderiv I I (f^[n]) x 0‖) atTop (𝓝 0)
    simp
  add_mem' := by
    intro u v hu hv
    change Tendsto (fun n : ℕ => ‖mfderiv I I (f^[n]) x u‖) atTop (𝓝 0) at hu
    change Tendsto (fun n : ℕ => ‖mfderiv I I (f^[n]) x v‖) atTop (𝓝 0) at hv
    have ht := hu.add hv
    rw [zero_add] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => norm_nonneg _) (fun n => ?_)
    rw [map_add]
    exact norm_add_le _ _
  smul_mem' := by
    intro r v hv
    change Tendsto (fun n : ℕ => ‖mfderiv I I (f^[n]) x v‖) atTop (𝓝 0) at hv
    change Tendsto (fun n : ℕ => ‖mfderiv I I (f^[n]) x (r • v)‖) atTop (𝓝 0)
    simpa only [map_smul,norm_smul,mul_zero] using hv.const_mul ‖r‖

namespace stableSpace

variable {I} {f : M ≃ₜ M} (hf : MDifferentiable I I f) (hi : MDifferentiable I I f.symm)

include hf in
theorem map_iff (x : M) (n : ℕ) (v : TangentSpace I x) :
    mfderiv I I (f^[n]) x v ∈ stableSpace I f (f^[n] x) ↔ v ∈ stableSpace I f x := by
  change Tendsto (fun k : ℕ => ‖mfderiv I I (f^[k]) (f^[n] x)
    (mfderiv I I (f^[n]) x v)‖) atTop (𝓝 0) ↔
    Tendsto (fun k : ℕ => ‖mfderiv I I (f^[k]) x v‖) atTop (𝓝 0)
  rw [← tendsto_add_atTop_iff_nat n (f := fun k : ℕ => ‖mfderiv I I (f^[k]) x v‖)]
  have eq (k : ℕ) : ‖mfderiv I I (f^[k+n]) x v‖ =
      ‖mfderiv I I (f^[k]) (f^[n] x) (mfderiv I I (f^[n]) x v)‖ := by
    rw [iterate_add,mfderiv_comp_apply x (BlockCharts.mdiff_iterate I hf k _)
      (BlockCharts.mdiff_iterate I hf n x)]
  simp only [eq]

noncomputable def ambient (n : ℕ) (x : M) : TangentSpace I x ≃L[ℝ] TangentSpace I (f^[n] x) :=
  let e := (power f n).toOpenPartialHomeomorph
  let he : e.MDifferentiable I I :=
    ⟨(BlockCharts.mdiff_iterate I hf n).mdifferentiableOn,
      (BlockCharts.mdiff_iterate I hi n).mdifferentiableOn⟩
  he.mfderiv (x := x) (mem_univ x)

theorem map_eq (n : ℕ) (x : M) :
    (stableSpace I f x).map (ambient hf hi n x).toLinearEquiv.toLinearMap =
      stableSpace I f (f^[n] x) := by
  ext v
  obtain ⟨u,rfl⟩ := (ambient hf hi n x).surjective v
  exact ⟨fun ⟨w,hw,he⟩ => (map_iff hf x n u).mpr
    ((ambient hf hi n x).injective he ▸ hw), fun h => ⟨u,(map_iff hf x n u).mp h,rfl⟩⟩

/-- D(f^n) on the subspaces of contracting vectors. -/
noncomputable def restriction (n : ℕ) (x : M) :
    stableSpace I f x ≃L[ℝ] stableSpace I f (f^[n] x) :=
  (ambient hf hi n x).ofSubmodules _ _ (map_eq hf hi n x)

theorem restriction_apply (n : ℕ) (x : M) (v : stableSpace I f x) :
    (restriction hf hi n x v).val = mfderiv I I (f^[n]) x v.val := rfl

noncomputable def Ks (n : ℕ) : ℝ :=
  ⨆ x, FiberCocycle.condition (restriction hf hi n x)

/-- Equation (1.1) in the Riemannian tangent spaces of the actual system. -/
def Equation11 : Prop :=
  Tendsto (fun n : ℕ => Real.log (Ks hf hi n) / (n : ℝ)) atTop (𝓝 0)

end stableSpace
end OneSided
