module

public import OneSided.UnstableRegularBoxes
public import OneSided.RotatedCriterion

/-!
# Regular holonomies on the actual stable and unstable leaves
-/

@[expose] public section
noncomputable section
open Function Filter Set Topology
open scoped ContDiff
namespace OneSided.UnstableRegular

open scoped OneSided.OrbitLeaf
variable {M E V : Type} [MetricSpace M] [CompactSpace M]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : M ≃ₜ M}

/-- One choice of intrinsic leaves and normalized leaf charts works for all
centers and tolerances, including at pairs on an unstable leg far from the
chosen centers of the source and target stable leaves. -/
def GoodPower (f : M ≃ₜ M) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  let _ : MeasurableSpace E := borel E
  ∃ (L : AtlasPower f) (C : Cocycle (⇑f) E) (D : LeafDifferential L.pair.forward C)
    (K : TangentAtlas D) (B : LocalRectangle L.pair.forward L.pair.backward),
    RegularBrackets K B

/-- Equality of the carriers is for the original map, independently of the
two positive powers used to choose the coordinate blocks and plaque size. -/
def RegularLeaves (f : M ≃ₜ M) (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  let _ : MeasurableSpace E := borel E
  ∃ (n : ℕ) (_ : 0 < n) (L : AtlasPower (power f n)) (C : Cocycle (⇑(power f n)) E)
    (D : LeafDifferential L.pair.forward C) (K : TangentAtlas D)
    (B : LocalRectangle L.pair.forward L.pair.backward),
    (∀ x, range (fun z : OrbitLeaf L.pair.forward x => z.pt) = Dynamics.stableSet f x) ∧
    (∀ x, range (fun z : OrbitLeaf L.pair.backward x => z.pt) = Dynamics.stableSet f.symm x) ∧
    RegularBrackets K B ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ ≤ B.ε ∧
      ∀ x y (z : OrbitLeaf L.pair.forward x), dist y z.pt < δ → RegularGerm (hol K B y z) ε

omit [FiniteDimensional ℝ E] in
lemma leaf_range (f : M ≃ₜ M) {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (A : PathAtlas (power (power f n) k)) (x : M) :
    range (fun z : OrbitLeaf A x => z.pt) = Dynamics.stableSet f x := by
  ext y
  rw [mem_stableSet_iff_asymptotic,← asymptotic_power_iff f hn,
    ← asymptotic_power_iff (power f n) hk]
  exact ⟨by rintro ⟨z,rfl⟩; exact z.stable,fun h => ⟨⟨y,h⟩,rfl⟩⟩

theorem GoodPower.original {n : ℕ} (hn : 0 < n) (h : GoodPower (power f n) E) :
    RegularLeaves f E := by
  let _ : MeasurableSpace E := borel E
  obtain ⟨L,C,D,K,B,h⟩ := h
  exact ⟨n,hn,L,C,D,K,B,leaf_range f hn L.positive _,
    leaf_range f.symm hn L.positive _,h,fun _ => h.ambient K⟩

variable [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {B : BlockCharts f E V} {J : M → M → E ≃ₗᵢ[ℝ] E}
    [ConnectedSpace M] [Nontrivial M]

theorem good_power (G : B.HolderChords J) (m : B.HorizontalMetric)
    (ht : B.StrictTransitions) (h : B.ZeroRate) : GoodPower f E := by
  let _ := B.nontrivial_horizontal G m
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  obtain ⟨O,hO⟩ := G.rotated_frames m ht
  let B' := B.conjugate O
  let G' := G.conjugate O
  let D := G'.settings (m.conjugate O)
  let F := (hO B'.stable_model.some).some
  let W := D.chords G'
  have h₁₁ : D.derivative.Equation11 :=
    (B'.equation11_iff D.J D.regular).mpr ((B.conjugate_zeroRate O).mpr h)
  have he (x z) : W.v x z = D.differential.coord x z - D.differential.coord x x := by
    change (D.chords G').v x z = (B'.stable_model.some.coord x z).1 -
      (B'.stable_model.some.coord x x).1
    rw [D.chords_apply G',B'.stable_model.some.coord_center]
    simp
  have hh := W.strictHolonomy D.differential he (D.chords_recenter G') D.rect D.lip h₁₁
    (BlockCharts.HolderChords.diagonalControl (H := D.frames) G')
  exact ⟨D.iterate,D.derivative,D.differential,D.atlas F,D.rect,
    regular_brackets _ hh D.lip h₁₁⟩

end OneSided.UnstableRegular
