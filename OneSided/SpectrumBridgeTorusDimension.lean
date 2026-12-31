module

public import OneSided.SpectrumBridgeDimension
public import OneSided.TorusClassification
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# The torus dimension equals the dimension of the manifold

The covering charts of the finite quotient give a nonempty coordinate
patch in the manifold. A model with corners has dense interior in its
range, so the same dimension argument works without a boundary hypothesis.
-/

@[expose] public section
open Function Set Module Topology
namespace OneSided

variable {W H M : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

theorem SpectrumBridge.finrank_eq_of_model {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (I : ModelWithCorners ℝ W H)
    (φ : OpenPartialHomeomorph E H) {x : E} (hx : x ∈ φ.source) :
    finrank ℝ E = finrank ℝ W := by
  apply le_antisymm
  · apply finrank_le_of_injOn (φ.open_source.mem_nhds hx)
      (I.continuous.comp_continuousOn φ.continuousOn)
    exact fun _ ha _ hb he => φ.injOn ha hb (I.injective he)
  let U := I.symm ⁻¹' φ.target
  have hu : IsOpen U := φ.open_target.preimage I.continuous_symm
  have hx' : I (φ x) ∈ U := by
    change I.symm (I (φ x)) ∈ φ.target
    rw [I.left_inv]
    exact φ.map_source hx
  obtain ⟨y,hy⟩ := mem_closure_iff.mp
    (I.range_subset_closure_interior (mem_range_self (φ x))) U hu hx'
  have hm : MapsTo I.symm (U ∩ interior (range I)) φ.symm.source := fun _ h => h.1
  apply finrank_le_of_injOn ((hu.inter isOpen_interior).mem_nhds hy)
    (φ.symm.continuousOn.comp I.continuous_symm.continuousOn hm)
  refine φ.symm.injOn.comp ?_ hm
  intro a ha b hb h
  exact (I.right_inv (interior_subset ha.2)).symm.trans
    ((congrArg I h).trans (I.right_inv (interior_subset hb.2)))

theorem SpectrumBridge.finrank_eq_of_manifold {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (I : ModelWithCorners ℝ W H)
    (φ : OpenPartialHomeomorph E M) {x : E} (hx : x ∈ φ.source) :
    finrank ℝ E = finrank ℝ W :=
  finrank_eq_of_model I (φ.trans (chartAt H (φ x))) (x := x)
    ⟨hx,mem_chart_source H (φ x)⟩

theorem TorusClassification.dimension {f : M → M} {n : ℕ} {Δ : Type*} [Group Δ] {r : ℝ}
    (C : TorusClassification f n Δ r) (I : ModelWithCorners ℝ W H) :
    n = finrank ℝ W := by
  obtain ⟨e,he,-⟩ := AddCircle.isLocalHomeomorph_coe (1 : ℝ) 0
  let φ : OpenPartialHomeomorph (RealCoords n) (StandardTorus n) :=
    OpenPartialHomeomorph.pi (fun _ : Fin n => e)
  have hφ : (0 : RealCoords n) ∈ φ.source := fun _ _ => he
  have hm := C.conj.symm.isLocalHomeomorph.comp C.covering.isLocalHomeomorph
  obtain ⟨ψ,hψ,-⟩ := hm (φ 0)
  have hd := SpectrumBridge.finrank_eq_of_manifold I (φ.trans ψ)
    (x := 0) ⟨hφ,hψ⟩
  simpa only [RealCoords,finrank_pi,Fintype.card_fin] using hd

end OneSided
