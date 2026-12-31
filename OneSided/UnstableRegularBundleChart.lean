module

public import OneSided.UnstableRegularStraighten

/-!
# A C¹ tangent bundle trivialization carrying the unstable bundle to a fixed subspace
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

def project (z : TangentBundle I M) : M × W :=
  (z.proj,L.A z.proj (read I p z.proj z.snd))

def includeVector (z : M × W) : TangentBundle I M :=
  ⟨z.1,write I p z.1 (L.B z.1 z.2)⟩

theorem project_smooth : ContMDiffOn (I.prod 𝓘(ℝ,W)) (I.prod 𝓘(ℝ,W)) 1
    L.project (TotalSpace.proj ⁻¹' L.O) := by
  let e := trivializationAt W (TangentSpace I) p
  have he : MapsTo id (TotalSpace.proj ⁻¹' L.O) e.source :=
    fun z hz => e.mem_source.mpr (L.sub hz)
  have h : ContMDiffOn (I.prod 𝓘(ℝ,W)) (I.prod 𝓘(ℝ,W)) 1 (@id (TangentBundle I M))
      (TotalSpace.proj ⁻¹' L.O) := contMDiffOn_id
  obtain ⟨h₁,h₂⟩ := (e.contMDiffOn_iff he).mp h
  have hr : ContMDiffOn (I.prod 𝓘(ℝ,W)) 𝓘(ℝ,W) 1
      (fun z : TangentBundle I M => read I p z.proj z.snd) (TotalSpace.proj ⁻¹' L.O) := by
    refine h₂.congr ?_
    rintro ⟨x,v⟩ hx
    exact e.continuousLinearMapAt_apply_of_mem ℝ (L.sub hx) v
  exact h₁.prodMk ((L.smooth.comp h₁ (fun _ h => h)).clm_apply hr)

theorem include_smooth : ContMDiffOn (I.prod 𝓘(ℝ,W)) (I.prod 𝓘(ℝ,W)) 1
    L.includeVector (L.O ×ˢ univ) := by
  let e := trivializationAt W (TangentSpace I) p
  have he : MapsTo L.includeVector (L.O ×ˢ univ) e.source :=
    fun _ hz => e.mem_source.mpr (L.sub hz.1)
  apply (e.contMDiffOn_iff he).mpr
  refine ⟨contMDiffOn_fst,?_⟩
  have hs : ContMDiffOn (I.prod 𝓘(ℝ,W)) 𝓘(ℝ,W) 1
      (fun z : M × W => L.B z.1 z.2) (L.O ×ˢ univ) :=
    (L.invSmooth.comp contMDiffOn_fst mapsTo_fst_prod).clm_apply contMDiffOn_snd
  refine hs.congr ?_
  rintro ⟨x,v⟩ hx
  have h := L.sub hx.1
  change (e ⟨x,write I p x (L.B x v)⟩).2 = L.B x v
  rw [← e.continuousLinearMapAt_apply_of_mem ℝ h]
  exact read_write h (L.B x v)

def chart : Trivialization W (TotalSpace.proj : TangentBundle I M → M) where
  toFun := L.project
  invFun := L.includeVector
  baseSet := L.O
  source := TotalSpace.proj ⁻¹' L.O
  target := L.O ×ˢ univ
  source_eq := rfl
  target_eq := rfl
  proj_toFun := fun _ _ => rfl
  map_source' := fun _ hx => ⟨hx,mem_univ _⟩
  map_target' := fun _ hx => hx.1
  left_inv' := by
    rintro ⟨x,v⟩ hx
    change x ∈ L.O at hx
    change (⟨x,write I p x (L.B x (L.A x (read I p x v)))⟩ : TangentBundle I M) = ⟨x,v⟩
    rw [L.left x hx,write_read (L.sub hx)]
  right_inv' := by
    rintro ⟨x,v⟩ hx
    have h : x ∈ L.O := hx.1
    change (x,L.A x (read I p x (write I p x (L.B x v)))) = (x,v)
    rw [read_write (L.sub h),L.right x h]
  open_baseSet := L.isOpen
  open_source := L.isOpen.preimage (FiberBundle.continuous_proj W (TangentSpace I))
  open_target := L.isOpen.prod isOpen_univ
  continuousOn_toFun := L.project_smooth.continuousOn
  continuousOn_invFun := L.include_smooth.continuousOn

instance : L.chart.IsLinear ℝ where
  linear y _ := ((L.A y).comp (read I p y)).toLinearMap.isLinear

theorem chart_straight {y : M} (hy : y ∈ L.chart.baseSet) (v : TangentSpace I y) :
    write I p p (L.chart ⟨y,v⟩).2 ∈ U p ↔ v ∈ U y := by
  change write I p p (L.A y (read I p y v)) ∈ U p ↔ _
  rw [L.straighten _ hy,write_read (L.sub hy)]

end Straightening
end OneSided.UnstableRegular
