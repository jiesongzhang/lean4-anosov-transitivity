module

public import OneSided.ProductCoverAnalysis
public import OneSided.ProductCoverPolynomial
public import OneSided.ProductCoverSimplyConnected
public import OneSided.RotatedCriterion

/-!
# Quantitative product data from the local graph criterion

This uses the original graph and derivative estimates. The rate is
unchanged by the Borel rotation. For the covering and its polynomial
estimate the only power retained is the product of the chart time and
the contraction time, with the original asymptotic classes.
-/

@[expose] public section

open Function Filter Metric Set Topology MeasureTheory Module
open scoped OneSided.OrbitLeaf unitInterval
namespace OneSided

variable {M : Type} [MetricSpace M] [CompactSpace M] {f : M ≃ₜ M}

namespace ProductCover

/-- One pair of intrinsic atlases for a positive iterate, with
uniform quantitative transport on some fixed radius. -/
def HasQuantitativePower (f : M ≃ₜ M) : Prop :=
  ∃ L : AtlasPower f, ∃ r : ℝ, 0 < r ∧ Quantitative L.pair.forward L.pair.backward r

theorem HasQuantitativePower.of_power {N : ℕ} (hN : 0 < N)
    (h : HasQuantitativePower (power f N)) : HasQuantitativePower f := by
  obtain ⟨L,r,hr,H⟩ := h
  have he : power (power f N) L.N = power f (N*L.N) := by
    ext z
    exact congrFun (iterate_mul (⇑f) N L.N).symm z
  have h' : ∃ P : AtlasPair (power f (N*L.N)), Quantitative P.forward P.backward r := by
    rw [← he]
    exact ⟨L.pair,H⟩
  obtain ⟨P,hP⟩ := h'
  exact ⟨⟨N*L.N,Nat.mul_pos hN L.positive,P⟩,r,hr,hP⟩

theorem trivial [Subsingleton M] (L : AtlasPower f) : HasQuantitativePower f := by
  let A := L.pair.forward
  let U := L.pair.backward
  refine ⟨L,1,zero_lt_one,?_⟩
  intro ε hε
  refine ⟨1,zero_lt_one,?_⟩
  intro x y hy
  have hxy := Subsingleton.elim x y
  subst y
  let o := OrbitLeaf.center A x
  refine ⟨⟨fun _ => o,rfl,continuous_const.continuousOn,0,fun p _ => ?_⟩,?_⟩
  · rw [Subsingleton.elim p.pt o.pt]
    exact Reach.refl _ _ _
  intro z _
  change dist o o ≤ 1 * (1 + U.leafDist x x)^ε
  have hn := (U.realizes hy).nonneg
  rw [dist_self]
  positivity

theorem HasQuantitativePower.cover [PreconnectedSpace M] (H : HasQuantitativePower f)
    (hb : SimplyConnectedBasis M) :
    ∃ (L : AtlasPower f) (h : Continuation L.pair.forward L.pair.backward),
      (∀ x : M, Surjective (h.project x) ∧ IsCoveringMap (h.project x) ∧
        SimplyConnectedSpace (Plane L.pair.forward L.pair.backward x)) ∧
      ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ ∀ {x : M} {γ : I → Plane L.pair.forward L.pair.backward x}
        {D : ℝ}, h.Arc γ D → ∀ s t,
          h.du (γ s) (γ t) + h.ds (γ t) (γ s) ≤ C * (1+D)^q := by
  obtain ⟨L,r,hr,Q⟩ := H
  let h := Q.continuation hr
  have hs := L.pair.fixed.shadowing
  obtain ⟨B,-⟩ := LocalRectangle.exists_small L.pair.forward L.pair.backward hs zero_lt_one
  refine ⟨L,h,fun x => ?_,h.polynomial_along hs hr Q⟩
  obtain ⟨ho,hc⟩ := h.covering hs x
  exact ⟨ho,hc,planeSimplyConnected hb B x⟩

end ProductCover

open ProductCover
namespace BlockCharts

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {B : BlockCharts f E V}

section Settings

variable [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E]
    [Nontrivial E] [ConnectedSpace M] [Nontrivial M] (D : B.Settings)
    (F : B.stable_model.some.FrameData)
    (W : D.frames.Chords D.A)
    (hv : ∀ x z, W.v x z = (B.stable_model.some.coord x z).1)
    (hr : W.Recenter) (hc : D.frames.DiagonalControl) (h : B.ZeroRate)

include F W hv hr hc h in
/-- The same short tests used in the proof of mixing also give (7.2)
on the entire manifold. -/
theorem Settings.quantitative : ∃ r : ℝ, 0 < r ∧ Quantitative D.A D.U r := by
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
  exact quantitative_of_smooth S D.iterate.pair.fixed V₀.volumes.diskMeasure J ok h11

end Settings

variable [ConnectedSpace M] {J : M → M → E ≃ₗᵢ[ℝ] E}

/-- No measurable choice of frames and no positive dimension
assumption are needed in the conclusion from local charts. -/
theorem HolderChords.quantitativePower (G : B.HolderChords J) (m : B.HorizontalMetric)
    (ht : B.StrictTransitions) (h : B.ZeroRate) : HasQuantitativePower f := by
  rcases subsingleton_or_nontrivial M with hM | hM
  · exact ProductCover.trivial (G.settings m).iterate
  let _ := B.nontrivial_horizontal G m
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  obtain ⟨O,hO⟩ := G.rotated_frames m ht
  let G' := G.conjugate O
  let D := G'.settings (m.conjugate O)
  let F := (hO (B.conjugate O).stable_model.some).some
  exact ⟨D.iterate,D.quantitative F (D.chords G') (D.chords_apply G')
    (D.chords_recenter G') (HolderChords.diagonalControl (H := D.frames) G')
    ((B.conjugate_zeroRate O).mpr h)⟩

end BlockCharts
end OneSided
