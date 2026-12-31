module

public import OneSided.BundleHolderGram
public import OneSided.BundleHolderRoot

/-!
# Local orthonormalization preserving Hölder regularity

Correct a family of columns on the right by the inverse of a local
square root of its Gram operator. The columns at the center are unchanged.
-/

@[expose] public section
noncomputable section
open Filter Topology
open scoped InnerProduct
namespace OneSided.BundleHolder

variable {X E W : Type*} [MetricSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {x : X}

theorem normalize {m : X → W →L[ℝ] W →L[ℝ] ℝ} {F : X → E →L[ℝ] W}
    (hm : LocalHolder m x) (hF : LocalHolder F x)
    (hs : ∀ᶠ y in 𝓝 x, ∀ u v, m y u v = m y v u)
    (his : ∀ u v, m x (F x u) (F x v) = inner ℝ u v) :
    ∃ B : X → E →L[ℝ] E, B x = 1 ∧ LocalHolder B x ∧
      ∀ᶠ y in 𝓝 x, ∀ u v, m y (F y (B y u)) (F y (B y v)) = inner ℝ u v := by
  let _ := FiniteDimensional.completeSpace ℝ E
  let G (y : X) := gram (m y) (F y)
  have hg : LocalHolder G x := gram_holder hm hF
  have he : G x = 1 := gram_id his
  obtain ⟨R,hr,hc,ha⟩ := square_root E
  let A := R ∘ G
  have hA : LocalHolder A x := hg.smooth R (by rwa [he])
  have ha₀ : A x = 1 := by rw [show A x = R (G x) from rfl,he,hr]
  have hi : (A x).IsInvertible := ⟨ContinuousLinearEquiv.refl ℝ E,ha₀.symm⟩
  have hb := hA.smooth ContinuousLinearMap.inverse (by
    rw [ha₀]
    exact contDiffAt_map_inverse (ContinuousLinearEquiv.refl ℝ E))
  refine ⟨ContinuousLinearMap.inverse ∘ A,?_,hb,?_⟩
  · rw [Function.comp_apply,ha₀]
    exact ContinuousLinearMap.inverse_id
  have ht : Tendsto G (𝓝 x) (𝓝 1) := he ▸ hg.continuousAt.tendsto
  filter_upwards [hs,ht.eventually ha,hA.continuousAt.eventually hi.eventually_nhds]
    with y hy hroot hinv u v
  have hgram : ((A y)†).comp (A y) = G y := hroot (gram_adjoint (F y) hy)
  rw [← gram_inner]
  change inner ℝ (G y ((A y).inverse u)) ((A y).inverse v) = inner ℝ u v
  rw [← hgram,ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_left,
    hinv.self_apply_inverse,hinv.self_apply_inverse]

end OneSided.BundleHolder

