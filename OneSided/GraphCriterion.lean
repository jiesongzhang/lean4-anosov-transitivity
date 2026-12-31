module

public import OneSided.ShortTests
public import OneSided.BlockSettings
public import OneSided.GraphTangent
public import OneSided.BlockHausdorff
public import OneSided.ChordTransportArea

/-!
# The one-sided criterion from stable graph coordinates

Each hypothesis can be checked on the stable coordinate graphs or
the one-step derivative. There are no measure, holonomy, disk, basin
or repeller hypotheses. The area estimate uses intrinsic Hausdorff
measure and the disk estimates use volume in normalized frames.
-/

@[expose] public section
open Function Filter Metric Set Topology MeasureTheory Module
open scoped OneSided.OrbitLeaf

namespace OneSided

variable {M E V : Type} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {f : M ≃ₜ M} {B : BlockCharts f E V}

namespace BlockCharts.Settings

variable (D : B.Settings)

noncomputable abbrev differential (D : B.Settings) :=
  B.leafDifferential D.metric D.iterate.positive D.A D.J D.regular

noncomputable def atlas (D : B.Settings) (F : B.stable_model.some.FrameData) :
    TangentAtlas D.differential := by
  apply Classical.choice
  obtain ⟨ρ,hρ,h⟩ := F.tangentFrames D.iterate.positive D.differential (fun _ _ => rfl)
  choose c hc ht using h
  let r := min ρ (1/16)
  have hr : 4 * r ≤ 4 * ρ := mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
  refine ⟨⟨r,lt_min hρ (by norm_num),min_le_right _ _,c,fun y => ?_,ht⟩⟩
  let K := (hc y).some
  exact { K with
    radius := lt_min hρ (by norm_num)
    source := fun x => (ball_subset_ball hr).trans (K.source x)
    target := fun x => (ball_subset_ball hr).trans (K.target x) }

variable [Nontrivial E] [ConnectedSpace M] [Nontrivial M]
    (F : B.stable_model.some.FrameData)
    (W : D.frames.Chords D.A)
    (hv : ∀ x z, W.v x z = (B.stable_model.some.coord x z).1)
    (hr : W.Recenter) (hc : D.frames.DiagonalControl) (h : B.ZeroRate)

include F W hv hr hc h

/-- Slides now follow from the rate condition and local calculations. -/
theorem hasSlides : Nonempty (D.iterate.pair.Slides D.derivative) := by
  let K := D.atlas F
  have h11 : D.derivative.Equation11 := (B.equation11_iff D.J D.regular).mpr h
  have he (x z) : W.v x z = D.differential.coord x z - D.differential.coord x x := by
    change W.v x z = (B.stable_model.some.coord x z).1 - (B.stable_model.some.coord x x).1
    rw [hv,B.stable_model.some.coord_center]
    simp
  obtain ⟨δ,ht⟩ := D.frames.holonomyScale D.lip h11 D.U
  obtain ⟨ε,hε,⟨R⟩⟩ := DiskExtension.exists_pos D.iterate.pair.fixed ht.1
  let S := D.scales K.pos hε K.cost
  have ok : S.SmoothTests := K.smoothTests W he hr hc h11 ht S rfl rfl R
  let V₀ := B.hausdorffDisks D.inv D.iterate.positive D.A
  let J := W.localHolonomy D.lip h11 D.rect D.differential he V₀
  exact ⟨(S.system D.iterate.pair.fixed V₀.volumes.diskMeasure J ok).slides⟩

theorem transitive_of_graphs : Transitive f :=
  B.transitive_of_adapted D.lip D.inv D.J D.regular (D.hasSlides F W hv hr hc h).some h

end BlockCharts.Settings
end OneSided
