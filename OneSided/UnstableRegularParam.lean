module

public import OneSided.UnstableRegularAxes
public import OneSided.UnstableRegularBundleChart

/-!
# Joint regularity of the unstable frame and recovery of the fiber parameter
-/

@[expose] public section
noncomputable section
open Manifold Bundle Function Filter Set Topology
open scoped ContDiff
namespace OneSided.UnstableRegular

open BundleHolder
namespace Straightening

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {U : ∀ x : M, Submodule ℝ (TangentSpace I x)} {p : M}
    (L : Straightening U p)
    [RiemannianBundle (fun x : M => TangentSpace I x)]

theorem param_smooth : ContMDiffOn (I.prod 𝓘(ℝ,U p)) (I.prod 𝓘(ℝ,W)) 1
    (fun z : M × U p => (⟨z.1,L.param z.1 z.2⟩ : TangentBundle I M)) (L.O ×ˢ univ) := by
  let j : U p →L[ℝ] W := (read I p p).comp (U p).subtypeL
  have h : ContMDiffOn (I.prod 𝓘(ℝ,U p)) (I.prod 𝓘(ℝ,W)) 1
      (fun z : M × U p => (z.1,j z.2)) (L.O ×ˢ univ) :=
    contMDiffOn_fst.prodMk (j.contMDiff.comp_contMDiffOn contMDiffOn_snd)
  exact L.include_smooth.comp h (fun _ hz => ⟨hz.1,mem_univ _⟩)

variable [FiniteDimensional ℝ W] {S : Submodule ℝ (TangentSpace I p)}
    (h : IsCompl S (U p))

def component (y : M) : TangentSpace I y →L[ℝ] U p :=
  ((proj h.symm).codRestrict (U p) (proj_mem h.symm)).comp (L.inward y)

theorem component_smooth : ContMDiffOn (I.prod 𝓘(ℝ,W)) 𝓘(ℝ,U p) 1
    (fun z : TangentBundle I M => L.component h z.proj z.snd) (TotalSpace.proj ⁻¹' L.O) := by
  let j : W →L[ℝ] U p := ((proj h.symm).codRestrict (U p) (proj_mem h.symm)).comp (write I p p)
  have h₁ : ContMDiffOn (I.prod 𝓘(ℝ,W)) 𝓘(ℝ,W) 1
      (fun z : TangentBundle I M => (L.project z).2) (TotalSpace.proj ⁻¹' L.O) :=
    contMDiff_snd.comp_contMDiffOn L.project_smooth
  exact j.contMDiff.comp_contMDiffOn h₁

theorem component_left {x : M} (hx : x ∈ L.O) (v : U p) :
    L.component h x (L.param x v) = v := by
  apply Subtype.ext
  change proj h.symm ((L.axes x hx).symm (L.axes x hx v)) = v
  rw [ContinuousLinearEquiv.symm_apply_apply,proj_self h.symm v.property]

theorem component_right {x : M} (hx : x ∈ L.O) (v : TangentSpace I x) :
    L.param x (L.component h x v) = v ↔ v ∈ U x := by
  obtain ⟨e,he⟩ := L.param_isEquiv x hx
  constructor
  · intro hv
    have hmem : L.param x (L.component h x v) ∈ U x := by
      rw [he]
      exact Subtype.property _
    rwa [hv] at hmem
  · intro hv
    obtain ⟨w,hw⟩ := e.surjective ⟨v,hv⟩
    have he' : L.param x w = v := (he w).trans (congrArg Subtype.val hw)
    rw [← he',L.component_left h hx]

end Straightening
end OneSided.UnstableRegular
