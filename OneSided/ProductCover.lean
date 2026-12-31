module

public import OneSided.ProductCoverDeck
public import OneSided.ProductCoverAsymptotic

/-!
# Lemma 7.1 and Proposition 7.2 for the original dynamics

The conclusion below refers only to a proper metric universal cover,
its locally isometric projection and a lift of the original dynamics.
Global product structure uses the intrinsic path distances on actual
asymptotic classes of that lift. No atlas, holonomy, model or selected
iterate appears in the definition of polynomial global product structure.
-/

@[expose] public section

open Manifold Function Filter Set Metric Topology Bundle
namespace OneSided

namespace ProductCover

variable {X : Type*} [MetricSpace X]

/-- Intrinsic path length distance computed using the metric upstairs.
Only pairs in a common slice are used. -/
noncomputable def intrinsic (s : Set X) (e w : X) := sInf (speeds s e w)

/-- Polynomial global product structure on the metric universal cover.
The two sets in this formula are defined by convergence of distances
under the actual lifted homeomorphism and its inverse. -/
def PolynomialGlobalProduct (F : X ≃ₜ X) : Prop :=
  ∃ (b : X → X → X) (C q : ℝ), Continuous (fun p : X × X => b p.1 p.2) ∧
    0 < C ∧ 0 < q ∧ ∀ e w,
      Dynamics.stableSet F.symm e ∩ Dynamics.stableSet F w = {b e w} ∧
      intrinsic (Dynamics.stableSet F.symm e) e (b e w) +
        intrinsic (Dynamics.stableSet F w) w (b e w) ≤ C * (1 + dist e w)^q

variable {M : Type} [MetricSpace M] [CompactSpace M] [PreconnectedSpace M]
  {f g : M ≃ₜ M} {A : PathAtlas g} {U : PathAtlas g.symm}

/-- Proposition 7.2 holds for every lift of f. -/
theorem Total.polynomial_original {h : Continuation A U}
    {hs : Dynamics.HasTwoSidedShadowing g} {x : M} {r : ℝ} {N : ℕ}
    (hr : 0 < r) (Q : Quantitative A U r) (hN : 0 < N) (hg : power f N = g)
    {F : Total h hs x ≃ₜ Total h hs x} (hf : Semiconj proj F f) : PolynomialGlobalProduct F := by
  obtain ⟨C,q,hC,hq,H⟩ := polynomial h hs hr Q
  refine ⟨meet,C,q,continuous_meet,hC,hq,?_⟩
  intro e w
  have hu : Dynamics.stableSet F.symm e = e.unstable := Set.ext fun v =>
    (mem_stableSet_iff_asymptotic F.symm e v).trans (unstable_iff hr Q hN hg hf e v)
  have ha : Dynamics.stableSet F w = w.stable := Set.ext fun v =>
    (mem_stableSet_iff_asymptotic F w v).trans (stable_iff hr Q hN hg hf w v)
  rw [hu,ha,intrinsic,intrinsic,(e.unstable_least w).csInf_eq,(w.stable_least e).csInf_eq]
  exact ⟨e.unique_meet w,(H e w).2⟩

/-- Metric universal covering with a uniform isometry radius and
polynomial global product structure for every lift of f. -/
def HasPolynomialCover (f : M ≃ₜ M) : Prop :=
  ∃ (Y : Type) (_ : MetricSpace Y) (p : Y → M), Surjective p ∧ IsCoveringMap p ∧
    SimplyConnectedSpace Y ∧ ProperSpace Y ∧ HasSegments Y ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ e : Y,
      (∀ v ∈ ball e δ, ∀ w ∈ ball e δ, dist (p v) (p w) = dist v w) ∧
        p '' ball e δ = ball (p e) δ) ∧
    (∃ F : Y ≃ₜ Y, Semiconj p F f) ∧ ∀ F : Y ≃ₜ Y, Semiconj p F f → PolynomialGlobalProduct F

theorem HasQuantitativePower.polynomial_cover [Nonempty M] (H : HasQuantitativePower f)
    (hb : SimplyConnectedBasis M) (hm : HasSegments M) : HasPolynomialCover f := by
  obtain ⟨L,r,hr,Q⟩ := H
  let h := Q.continuation hr
  let hs := L.pair.fixed.shadowing
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  obtain ⟨ho,hc,hsc,hp,hs',_,F,_,hF,_⟩ := Total.deck_data hb hr Q L.positive
    (f := f) rfl h hs x
  exact ⟨Total h hs x,inferInstance,Total.proj,ho,hc,hsc,hp,hs',
    Total.local_isometry h hs hm x,⟨F,hF⟩,fun _ hf =>
      Total.polynomial_original hr Q L.positive rfl hf⟩

end ProductCover

open ProductCover
namespace AnosovSplitting


variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [RiemannianBundle (fun x : M => TangentSpace I x)]
    {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    [CompactSpace M] [ConnectedSpace M] {T E V : Type} [MetricSpace T] [CompactSpace T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {F : FrameAtlas M T E V} (A : AnosovSplitting I f S U)
    (hf : ContMDiff I I 1 f) (hi : ContMDiff I I 1 f.symm)
    (adapt : F.Adapted I S U) (smooth : F.Smooth I)
    [IsManifold I 1 M] (param : F.JointParam I) (G : F.Horizontal f)

include A hf hi adapt smooth param G

variable [FiniteDimensional ℝ W]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]


/-- The one-sided distortion condition on the original tangent map
yields polynomial global product structure on its metric universal
cover, under the compact adapted frame hypotheses. -/
theorem polynomialCover
    (rate : stableSpace.Equation11 (hf.mdifferentiable one_ne_zero)
      (hi.mdifferentiable one_ne_zero)) : HasPolynomialCover f :=
  (A.quantitativePower hf hi adapt smooth param G rate).polynomial_cover
    (basis_of_model I) (riemannian_segments I)

end AnosovSplitting

namespace CenteredFamily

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
    [CompactSpace M] [ConnectedSpace M] [FiniteDimensional ℝ W]
    {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (A : AnosovSplitting I f S U) (ha : C.Adapted I S U)
    (hp : A.ProjectedLog E log) (hd : C.RegularRow I log f)
    (hf : ContMDiff I I 1 f) (hi : ContMDiff I I 1 f.symm)

include h hj hl A ha hp hd hf hi

/-- Lemma 7.1 and Proposition 7.2 under the same local hypotheses
as the one-sided mixing result. -/
theorem polynomialCover
    (rate : stableSpace.Equation11 (hf.mdifferentiable one_ne_zero)
      (hi.mdifferentiable one_ne_zero)) : HasPolynomialCover f :=
  (C.quantitativePower h hj hl A ha hp hd hf hi rate).polynomial_cover
    (basis_of_model I) (riemannian_segments I)

end CenteredFamily
end OneSided
