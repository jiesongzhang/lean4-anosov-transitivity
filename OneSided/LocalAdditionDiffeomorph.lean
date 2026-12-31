module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Turning inverse germs into a local diffeomorphism

The two sides need only have the inverse identities on neighborhoods.
Restricting each open set by the preimage of the other gives an
explicit partial diffeomorphism.
-/

@[expose] public section
noncomputable section
open Manifold Function Filter Set Topology
open scoped ContDiff
namespace OneSided.LocalAddition

variable {W H M Z : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem local_diffeomorph {f : Z → M} {g : M → Z} {x : Z}
    (hf : ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℝ,Z) I 1 f z ∧ g (f z) = z)
    (hg : ∀ᶠ y in 𝓝 (f x), ContMDiffAt I 𝓘(ℝ,Z) 1 g y ∧ f (g y) = y) :
    IsLocalDiffeomorphAt 𝓘(ℝ,Z) I 1 f x := by
  obtain ⟨S,hS,oS,xS⟩ := eventually_nhds_iff.mp hf
  obtain ⟨T,hT,oT,xT⟩ := eventually_nhds_iff.mp hg
  let Φ : PartialDiffeomorph 𝓘(ℝ,Z) I Z M 1 := {
    toFun := f
    invFun := g
    source := S ∩ f ⁻¹' T
    target := T ∩ g ⁻¹' S
    map_source' := fun z hz => ⟨hz.2,show g (f z) ∈ S by rw [(hS z hz.1).2]; exact hz.1⟩
    map_target' := fun y hy => ⟨hy.2,show f (g y) ∈ T by rw [(hT y hy.1).2]; exact hy.1⟩
    left_inv' := fun z hz => (hS z hz.1).2
    right_inv' := fun y hy => (hT y hy.1).2
    open_source := isOpen_iff_mem_nhds.mpr fun z hz =>
      inter_mem (oS.mem_nhds hz.1) ((hS z hz.1).1.continuousAt.preimage_mem_nhds (oT.mem_nhds hz.2))
    open_target := isOpen_iff_mem_nhds.mpr fun y hy =>
      inter_mem (oT.mem_nhds hy.1) ((hT y hy.1).1.continuousAt.preimage_mem_nhds (oS.mem_nhds hy.2))
    contMDiffOn_toFun := fun z hz => (hS z hz.1).1.contMDiffWithinAt
    contMDiffOn_invFun := fun y hy => (hT y hy.1).1.contMDiffWithinAt
  }
  exact PartialDiffeomorph.isLocalDiffeomorphAt 𝓘(ℝ,Z) I 1 Φ (x := x) ⟨xS,xT⟩

end OneSided.LocalAddition
