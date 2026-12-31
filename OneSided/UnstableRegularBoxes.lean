module

public import OneSided.UnstableRegularHolonomy

/-!
# Uniform product boxes for regular holonomy
-/

@[expose] public section
noncomputable section
open Function Filter Set Topology
open scoped ContDiff
namespace OneSided.UnstableRegular

open scoped OneSided.OrbitLeaf
open Metric

variable {M E : Type} [MetricSpace M] [CompactSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    {f : M ≃ₜ M} {N : ℕ} {C : Cocycle (⇑f) E}
    {H : C.StepCharts} {A : PathAtlas (power f N)} {U : PathAtlas (power f N).symm}
    {D : LeafDifferential A C} {B : LocalRectangle A U} (K : TangentAtlas D)

theorem RegularBrackets.ambient (h : RegularBrackets K B) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ B.ε ∧ ∀ x y (z : OrbitLeaf A x),
      dist y z.pt < δ → RegularGerm (hol K B y z) ε := by
  obtain ⟨r,hr,hh⟩ := h ε he
  obtain ⟨η,hη,ht⟩ := U.short_of_bounded B.r hr
  have hC : IsCompact {p : M × M | dist p.1 p.2 ≤ B.ε} :=
    (isClosed_le (continuous_fst.dist continuous_snd) continuous_const).isCompact
  have hu := hC.uniformContinuousOn_of_continuous B.continuous
  obtain ⟨δ,hδ,hb⟩ := uniformContinuousOn_iff.mp hu η hη
  refine ⟨min δ B.ε,lt_min hδ B.pos,min_le_right _ _,fun x y z hz => ?_⟩
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hz
  apply hh x y z h₂
  apply ht _ _ (B.spec y z.pt h₂.le).2
  have he : dist z.pt z.pt ≤ B.ε := by rw [dist_self]; exact B.pos.le
  have h₀ : B.meet z.pt z.pt = z.pt :=
    B.eq_of_reach he ((Reach.refl _ _ _).mono A.nonneg B.r_pos.le)
      ((Reach.refl _ _ _).mono U.nonneg B.r_pos.le)
  have hs : dist (z.pt,z.pt) (y,z.pt) < δ := by
    rw [Prod.dist_eq,dist_self,dist_comm]
    exact max_lt h₁ hδ
  have hv : dist (B.meet z.pt z.pt) (B.meet y z.pt) < η :=
    hb (z.pt,z.pt) he (y,z.pt) h₂.le hs
  rwa [h₀] at hv

end OneSided.UnstableRegular
