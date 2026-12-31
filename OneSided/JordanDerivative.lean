module

public import OneSided.JordanDistortion
public import OneSided.BundleMetricJordan
public import OneSided.BundleMetricDistance

/-!
# The derivative on the stable bundle of the four-torus

The differential of every iterate is the corresponding power of the
integral block action in the flat charts. We transport the isometric
eigenline coordinates to the actual contracting tangent spaces, obtaining
the displayed formula from the paper at every base point.
-/

@[expose] public section
noncomputable section
open Manifold Bundle Function
open scoped ContDiff
namespace OneSided.Jordan
open FlatTorus

local notation "I" => 𝓘(ℝ,Space)

scoped instance charts : ChartedSpace Space Torus :=
  (translation_charts q_add q_surjective q_local).choose

theorem flatAtlas : TranslationAtlas q :=
  (translation_charts q_add q_surjective q_local).choose_spec

scoped instance smoothTorus : IsManifold I ∞ Torus := flatAtlas.manifold

scoped instance flatBundle : RiemannianBundle (fun x : Torus => TangentSpace I x) :=
  flatAtlas.flat

scoped instance continuousBundle :
    IsContinuousRiemannianBundle Space (fun x : Torus => TangentSpace I x) := by
  exact ⟨⟨flatAtlas.metric.inner,flatAtlas.metric.toContinuousRiemannianMetric.continuous,
    fun _ _ _ => rfl⟩⟩

scoped instance smoothBundle :
    IsContMDiffRiemannianBundle I ∞ Space (fun x : Torus => TangentSpace I x) := by
  let _ : RiemannianBundle (fun x : Torus => TangentSpace I x) := ⟨flatAtlas.metric.toRiemannianMetric⟩
  infer_instance

theorem flat_cont : BundleMetric.ContinuousMetric flatBundle :=
  continuousBundle

namespace Intrinsic

/-- The distance induced by the flat Riemannian metric, with the given torus topology. -/
abbrev distance : MetricSpace Torus :=
  BundleMetric.pathMetric flat_cont

theorem riemannian :
    letI : PseudoEMetricSpace Torus := @PseudoMetricSpace.toPseudoEMetricSpace Torus distance.toPseudoMetricSpace
    IsRiemannianManifold I Torus :=
  BundleMetric.riemannian_pathMetric flat_cont

end Intrinsic


namespace Spectrum
variable {A : SL} (D : Spectrum A)
    (hf : MDifferentiable I I (toral A)) (hi : MDifferentiable I I (toral A).symm)

/-- Exact finite-time formula in an orthonormal frame of the stable bundle. -/
def Formula : Prop :=
  ∃ b : ∀ x : Torus, Plane ≃ₗᵢ[ℝ] stableSpace I (toral A) x,
    ∀ n : ℕ, ∀ x : Torus, ∀ u : Plane,
      stableSpace.restriction hf hi n x (b x u) =
        b ((toral A)^[n] x) (D.r^n • vec (u 0 + (n:ℝ)/D.r * u 1) (u 1))

theorem formula (Q : TranslationAtlas q)
    (hn : ∀ x : Torus, ∀ v : TangentSpace I x, ‖v‖ = ‖tangentSpaceCastModel I x v‖)
    (H : AnosovSplitting I (toral A) (fiber (axis D.v)) (fiber (axis D.w))) :
    D.Formula hf hi := by
  let e := stableFrame H hn
  let b (x : Torus) := (coordinates D.norm_v).trans (e x).symm
  have eb (x : Torus) (u : Plane) : e x (b x u) = coordinates D.norm_v u :=
    (e x).apply_symm_apply _
  refine ⟨b,fun n x u => ?_⟩
  apply (e _).injective
  rw [eb,← restriction_formula (linear A) D.norm_v D.pos D.stable]
  apply Subtype.ext
  have he : tangentSpaceCastModel I x (b x u).val = frame D.v u :=
    congrArg Subtype.val (eb x u)
  unfold e
  rw [stableFrame_apply,stableSpace.restriction_apply,Q.tangent_pow (semiconj A),he]
  rfl

/-- Pointwise and maximal distortion agree. The formula includes the
two-sided quadratic bounds, divergence and the sharp leading constant. -/
def Growth : Prop :=
  (∀ n : ℕ, ∀ x : Torus,
    FiberCocycle.condition (stableSpace.restriction hf hi n x) = D.Ks n) ∧
  stableSpace.Ks hf hi = D.Ks ∧
  (∀ n : ℕ, 1 + ((n:ℝ)/D.r)^2 ≤ stableSpace.Ks hf hi n ∧
    stableSpace.Ks hf hi n ≤ (1+(n:ℝ)/D.r)^2) ∧
  Filter.Tendsto (fun n : ℕ => stableSpace.Ks hf hi n / (n:ℝ)^2) Filter.atTop
    (nhds ((D.r⁻¹)^2)) ∧
  Filter.Tendsto (stableSpace.Ks hf hi) Filter.atTop Filter.atTop ∧
  ¬ BddAbove (Set.range (stableSpace.Ks hf hi))

theorem growth_on_torus (Q : TranslationAtlas q)
    (hn : ∀ x : Torus, ∀ v : TangentSpace I x, ‖v‖ = ‖tangentSpaceCastModel I x v‖)
    (H : AnosovSplitting I (toral A) (fiber (axis D.v)) (fiber (axis D.w))) :
    D.Growth hf hi ∧ stableSpace.Equation11 hf hi := by
  have hs := maps_axis (linear A) D.pos D.stable
  have h : stableSpace.Ks hf hi = D.Ks := funext fun n =>
    Q.Ks (semiconj A) hn H hs hf hi n
  refine ⟨⟨Q.condition (semiconj A) hn H hs hf hi,h,?_⟩,?_⟩
  · rw [h]
    exact ⟨D.Ks_bounds,D.asymptotic,D.diverges,D.unbounded⟩
  · rw [stableSpace.Equation11,h]
    exact D.equation11

end Spectrum
end OneSided.Jordan
