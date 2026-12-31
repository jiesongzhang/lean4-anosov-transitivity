module

public import OneSided.CenteredLog
public import OneSided.UniformFamily

/-!
# Constructing the metric atlas from germs

Uniformity of the derivative first gives a common bi-Lipschitz
neighborhood. Short paths give surjectivity onto a ball. Shrinking
only the radius used by the atlas preserves both inverse identities.
-/

@[expose] public section
open Manifold Function Topology Filter Set Metric Bundle

namespace OneSided.CenteredFamily
variable {W H M T E V : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [MetricSpace T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : M ≃ₜ M} (C : CenteredFamily M T E V)
    {log : ∀ x : M, M → TangentSpace I x}
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [CompactSpace T]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [IsManifold I 1 M]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    (h : C.Smooth I) (hj : C.JointParam I) (hl : C.CommonLog I log)

include h hj hl

theorem atlas :
    ∃ F : FrameAtlas M T E V, F.π = C.π ∧ F.φ = C.φ ∧ F.χ = C.coord I log ∧ F.Smooth I := by
  obtain ⟨r,hr,hc⟩ := C.common_radius h hl
  obtain ⟨d,L,hd,hL,hb⟩ := C.uniform_bounds h hj
  let R := min r d
  have hp : 0 < R := lt_min hr hd
  have hc' (p z) (hz : ‖z‖ ≤ R) := hc p z (hz.trans (min_le_left _ _))
  have lower (p z) (hz : ‖z‖ ≤ R) : ‖z‖ ≤ L * dist (C.φ p z) (C.φ p 0) := by
    have he := (hb p z 0 (hz.trans (min_le_right _ _)) (norm_zero.trans_le hd.le)).2
    rwa [dist_zero_right] at he
  have lift (p x) (hx : dist (C.π p) x < R/L) :
      C.φ p (C.coord I log p x) = x ∧ ‖C.coord I log p x‖ ≤ L * dist (C.π p) x := by
    have hm : x ∈ ball (C.φ p 0) (R/L) := by rwa [mem_ball,C.center,dist_comm]
    obtain ⟨z,hz,rfl⟩ := lift_of_lower hp hL (fun z hz => (hc' p z hz).1) (lower p) hm
    have hz' := mem_closedBall_zero_iff.mp (ball_subset_closedBall hz)
    rw [(hc' p z hz').2]
    exact ⟨rfl,by simpa only [C.center,dist_comm (C.π p)] using lower p z hz'⟩
  let δ := min R (R/L)
  have small {z : E × V} (hz : ‖z‖ < δ) : ‖z‖ ≤ R := (lt_min_iff.mp hz).1.le
  refine ⟨{
    «π» := C.π
    proj := C.proj
    onto := C.onto
    φ := C.φ
    χ := C.coord I log
    center := C.center
    d := δ
    radius := lt_min hp (div_pos hp hL)
    A := L
    B := L
    posA := hL
    posB := hL
    left := fun p z hz => (hc' p z (small hz)).2
    right := fun p x hx => (lift p x (lt_min_iff.mp hx).2).1
    chart := fun p z w hz hw => (hb p z w ((small hz).trans (min_le_right _ _))
      ((small hw).trans (min_le_right _ _))).1
    lift := fun p x hx => (lift p x (lt_min_iff.mp hx).2).2
  },rfl,rfl,rfl,fun p z hz => (hc' p z (small hz)).1⟩

variable [CompactSpace M] {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}

theorem realize (A : AnosovSplitting I f S U) (ha : C.Adapted I S U)
    (hp : A.ProjectedLog E log) (hd : C.RegularRow I log f) :
    ∃ F : FrameAtlas M T E V, F.Adapted I S U ∧ F.Smooth I ∧ F.JointParam I ∧
      Nonempty (F.Horizontal f) := by
  obtain ⟨F,hπ,hφ,hχ,hs⟩ := C.atlas h hj hl
  cases F
  simp only at hπ hφ hχ
  subst_vars
  have build {F : FrameAtlas M T E V} (hs : F.Smooth I) (ha : F.Adapted I S U)
      (hj : F.JointParam I) (hg : Nonempty (F.Horizontal f)) :
      ∃ F : FrameAtlas M T E V, F.Adapted I S U ∧ F.Smooth I ∧ F.JointParam I ∧
        Nonempty (F.Horizontal f) := ⟨F,ha,hs,hj,hg⟩
  refine build hs ⟨ha.horizontal,ha.vertical,ha.normS,ha.normU⟩ hj ?_
  exact A.horizontal_of_local_derivative ⟨ha.horizontal,ha.vertical,ha.normS,ha.normU⟩
    hs (fun p y _ => C.coord_spec h p y) hp hd

end OneSided.CenteredFamily
