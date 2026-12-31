module

public import OneSided.BundleHolderBounds
public import OneSided.BundleHolderChoice

/-!
# Simultaneous estimates in a finite selection of charts
-/

@[expose] public section
open Manifold Bundle Filter Topology
namespace OneSided.BundleHolder

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M] [CompactSpace M] {g : M → M}

theorem uniform_carry (C : LocalChoice (domain I)) (hg : ContMDiff I I 2 g) :
    ∃ K δ : ℝ, 1 ≤ K ∧ 0 < δ ∧ ∀ x y, dist x y < δ →
      dist (g x) (g y) ≤ K * dist x y ∧
      ‖carry I (C.c x) x y‖ ≤ K ∧
      ∀ v : TangentSpace I x, ‖mfderiv I I g y (carry I (C.c x) x y v) -
        carry I (C.c (g x)) (g x) (g y) (mfderiv I I g x v)‖ ≤ K * dist x y * ‖v‖ := by
  let P (a b x y : M) (K : ℝ) := dist (g x) (g y) ≤ K * dist x y ∧
    ‖carry I a x y‖ ≤ K ∧
    ∀ v : TangentSpace I x, ‖mfderiv I I g y (carry I a x y v) -
        carry I b (g x) (g y) (mfderiv I I g x v)‖ ≤ K * dist x y * ‖v‖
  refine C.uniform_pair hg.continuous P ?_ ?_
  · rintro a b x y K K' h ⟨hl,hc,hd⟩
    exact ⟨hl.trans (by gcongr),hc.trans h,fun v => (hd v).trans (by gcongr)⟩
  intro p a b ha hb
  obtain ⟨A,_,hl⟩ := manifold_lip ((hg p).of_le one_le_two)
  obtain ⟨B,_,hc⟩ := carry_bound ha
  obtain ⟨D,_,hd⟩ := carry_defect hg ha hb
  refine ⟨max A (max B D),?_⟩
  filter_upwards [hl,hc,hd] with t hl' hc' hd'
  have hA : A ≤ max A (max B D) := le_max_left _ _
  have hB : B ≤ max A (max B D) := (le_max_left _ _).trans (le_max_right _ _)
  have hD : D ≤ max A (max B D) := (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨hl'.trans (by gcongr),hc'.trans hB,fun v => (hd' v).trans (by gcongr)⟩

end OneSided.BundleHolder

