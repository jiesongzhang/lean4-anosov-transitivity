module

public import OneSided.LocalAdditionLog

/-!
# Global choice of the logarithm along the diagonal

Only the first endpoint is used for the partition weights. The two
endpoints need not lie in a common member of an auxiliary chosen atlas
away from the diagonal.
-/

@[expose] public section
noncomputable section
open Manifold Bundle Function Filter Set Topology
open scoped ContDiff
namespace OneSided.LocalAddition

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H} [I.Boundaryless]
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem exists_log [CompactSpace M] [FiniteDimensional ℝ W] :
    ∃ L : ∀ x : M, M → TangentSpace I x, Regular I L := by
  classical
  let V (a : M) := (extChartAt I a).source
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover V
    (fun a => isOpen_extChartAt_source a)
    (fun y _ => mem_iUnion_of_mem y (mem_extChartAt_source _))
  have ho : (univ : Set M) ⊆ ⋃ i : s, V i.val := by
    intro y hy
    obtain ⟨a,ha,hay⟩ := mem_iUnion₂.mp (hs hy)
    exact mem_iUnion_of_mem ⟨a,ha⟩ hay
  obtain ⟨c,hc⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ
    (fun i : s => V i.val) (fun i => isOpen_extChartAt_source _) ho
  let L (y z : M) : TangentSpace I y := ∑ i : s, piece I i.val (c i) y z
  have hL (a : M) (p : W × W) :
      expression I L a p = ∑ i : s, expression I (piece I i.val (c i)) a p := by
    simp only [expression,L,map_sum]
  refine ⟨L,fun y => ?_,fun a y hy => ?_,fun a y hy => ?_⟩
  · simp only [L,piece,sub_self,map_zero,smul_zero,Finset.sum_const_zero]
  · simp only [funext (hL a)]
    exact ContDiffAt.sum (fun i _ => piece_smooth hy (c i).contMDiff (hc i))
  · have hm : ∑ i : s, c i y = 1 := by
      simpa only [finsum_eq_sum_of_fintype] using c.sum_eq_one (mem_univ y)
    have hh := HasFDerivAt.fun_sum (u := Finset.univ) (fun i (_ : i ∈ (Finset.univ : Finset s)) =>
      piece_derivative hy (c := c i) (b := i.val) (hc i))
    rw [← Finset.sum_smul,hm,one_smul] at hh
    simp only [hL]
    exact hh

end OneSided.LocalAddition
