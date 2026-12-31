module

public import OneSided.BundleHolderProjector
public import OneSided.LocalAdditionCoordinates

/-!
# Compact coordinate patches containing a designated chart

Only finitely many reference charts are kept. At each point the
next reference chart can be chosen with a whole neighborhood of its
coordinate in the corresponding compact patch.
-/

@[expose] public section
noncomputable section
open Manifold Bundle Function Filter Set Topology
open scoped ContDiff
namespace OneSided.UnstableRegular

open BundleHolder
variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H} [I.Boundaryless]
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [FiniteDimensional ℝ W]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}

def Q (h : ∀ x, IsCompl (S x) (U x)) (a : M) (u : W) : W →L[ℝ] W :=
  projector (fun x => (h x).symm) a ((extChartAt I a).symm u)

omit [I.Boundaryless] [FiniteDimensional ℝ W] [RiemannianBundle (fun x : M => TangentSpace I x)] [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)] in
theorem domain_iff {a y : M} : y ∈ domain I a ↔ y ∈ (extChartAt I a).source := by
  rw [extChartAt_source I]
  rfl

structure System (h : ∀ x, IsCompl (S x) (U x)) (p : M) where
  s : Finset M
  L : ℝ
  K : M → Set W
  compact : ∀ i, IsCompact (K i)
  valid : ∀ i ∈ s, ∀ u ∈ K i, ∃ y ∈ domain I i, extChartAt I i y = u ∧
    ‖read I i y‖ ≤ L ∧ ‖write I i y‖ ≤ L ∧ ContinuousAt (Q h i) u
  cover : ∀ y, ∃ i ∈ s, y ∈ domain I i ∧ extChartAt I i y ∈ interior (K i)
  member : p ∈ s
  central : extChartAt I p p ∈ interior (K p)

theorem system [CompactSpace M] [IsRiemannianManifold I M]
    {f : M ≃ₜ M} (A : AnosovSplitting I f S U)
    (hf : ContMDiff I I 2 f) (hi : ContMDiff I I 2 f.symm) (p : M) :
    Nonempty (System A.split p) := by
  classical
  let h := A.split
  let B := A.reverse (hf.mdifferentiable (by norm_num)) (hi.mdifferentiable (by norm_num))
  have aux (a : M) : ∃ L : ℝ, ∀ᶠ y in 𝓝 a, y ∈ domain I a ∧
      ‖read I a y‖ ≤ L ∧ ‖write I a y‖ ≤ L ∧ ContinuousAt (Q h a) (extChartAt I a y) := by
    obtain ⟨r,_,hr⟩ := read_bound (mem_domain I a)
    obtain ⟨w,_,hw⟩ := write_bound (mem_domain I a)
    have hq := projector_holder B hi hf a
    refine ⟨max r w,?_⟩
    filter_upwards [domain_nhds I a,hr,hw,hq.eventually] with y hy hy₁ hy₂ hc
    refine ⟨hy,hy₁.trans (le_max_left _ _),hy₂.trans (le_max_right _ _),?_⟩
    have he := domain_iff.mp hy
    have hd : ContinuousAt (projector B.split a)
        ((extChartAt I a).symm (extChartAt I a y)) := by
      rw [(extChartAt I a).left_inv he]
      exact hc.continuousAt
    exact hd.comp (LocalAddition.inverse_smooth ((extChartAt I a).map_source he)).continuousAt
  choose L hl using aux
  choose K hK hc hs using fun a : M =>
    exists_mem_nhds_isClosed_subset (show {y : M | y ∈ domain I a ∧
      ‖read I a y‖ ≤ L a ∧ ‖write I a y‖ ≤ L a ∧ ContinuousAt (Q h a) (extChartAt I a y)}
       ∈ 𝓝 a from hl a)
  let D (a : M) := extChartAt I a '' K a
  have hd (a y : M) (hy : y ∈ interior (K a)) : extChartAt I a y ∈ interior (D a) := by
    have ht := (extChartAt I a).map_source
      (domain_iff.mp (hs a (interior_subset hy)).1)
    have hn : ∀ᶠ u in 𝓝 (extChartAt I a y), (extChartAt I a).symm u ∈ K a := by
      apply (LocalAddition.inverse_smooth ht).continuousAt.eventually
      rw [(extChartAt I a).left_inv (domain_iff.mp (hs a (interior_subset hy)).1)]
      exact mem_interior_iff_mem_nhds.mp hy
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hn,(isOpen_extChartAt_target (I := I) a).eventually_mem ht] with u hu htu
    exact ⟨_,hu,(extChartAt I a).right_inv htu⟩
  obtain ⟨s,hcov⟩ := isCompact_univ.elim_finite_subcover (fun i => interior (K i))
    (fun _ => isOpen_interior)
    (fun y _ => mem_iUnion_of_mem y (mem_interior_iff_mem_nhds.mpr (hK y)))
  obtain ⟨C,hC⟩ := (((insert p s).finite_toSet).image L).bddAbove
  refine ⟨⟨insert p s,C,D,?_,?_,?_,Finset.mem_insert_self _ _,
    hd p p (mem_interior_iff_mem_nhds.mpr (hK p))⟩⟩
  · intro i
    exact (hc i).isCompact.image_of_continuousOn (fun y hy =>
      (LocalAddition.chart_smooth (domain_iff.mp (hs i hy).1)).continuousAt.continuousWithinAt)
  · intro i hi u hu
    obtain ⟨y,hy,rfl⟩ := hu
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hs i hy
    have hb : L i ≤ C := hC (mem_image_of_mem L hi)
    exact ⟨y,h₁,rfl,h₂.trans hb,h₃.trans hb,h₄⟩
  · intro y
    obtain ⟨i,hi,hy⟩ := mem_iUnion₂.mp (hcov (mem_univ y))
    exact ⟨i,Finset.mem_insert_of_mem hi,(hs i (interior_subset hy)).1,hd i y hy⟩

end OneSided.UnstableRegular
