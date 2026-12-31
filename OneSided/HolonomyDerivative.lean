module

public import OneSided.HolonomyChart

/-!
# Derivative of a rescaled disk with short pulled-back legs

The inverse times in the two leaves may differ. At the short leg one
obtains the actual limit of frame transports. Both long products are
ordinary derivatives of iterates. The endpoint charts are needed only
at the two given endpoints.
-/

@[expose] public section
open Function Filter Set Topology
namespace OneSided.Cocycle.StepCharts

variable {M E : Type} [MetricSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : M ≃ₜ M} {N : ℕ} {C : Cocycle (⇑f) E} {H : C.StepCharts}
  {A : PathAtlas (power f N)} {U : PathAtlas (power f N).symm} {δ : ℝ}

/-- Uniform short-leg estimates for the linear transport. -/
def HolonomyScale (H : C.StepCharts) (N : ℕ) (U : PathAtlas (power f N).symm) (δ : ℝ) :
    Prop :=
  0 < δ ∧ H.UniformTail N U δ ∧ ∀ x y, Reach (power f N).symm U.θ δ x y →
    ∃ T : E ≃L[ℝ] E,
      Tendsto (fun n => (H.approx N x y n).toContinuousLinearMap) atTop
        (𝓝 T.toContinuousLinearMap) ∧
      distortion T ≤ 2 ∧ ‖T.symm.toContinuousLinearMap‖ ≤ 2

variable [CompactSpace M] [FiniteDimensional ℝ E] [Nontrivial E]

theorem holonomyScale (H : C.StepCharts) (hf : LocallyLipschitz f)
    (h11 : C.Equation11) (U : PathAtlas (power f N).symm) :
    ∃ δ : ℝ, H.HolonomyScale N U δ := by
  obtain ⟨δ,q,hδ,hq,hq',h⟩ := H.uniform_holonomy hf h11 U zero_lt_one
  refine ⟨δ,hδ,⟨q,hq,hq',fun x y hxy => ?_⟩,fun x y hxy => ?_⟩
  · obtain ⟨T,hT,hi,_,_,ht⟩ := h x y hxy
    exact ⟨T,hT,fun n => by simpa only [one_mul] using hi n,ht.trans (by norm_num)⟩
  · obtain ⟨T,hT,_,hd,hi,_⟩ := h x y hxy
    exact ⟨T,hT,hd,hi⟩

open OrbitLeaf

namespace Chords

variable (V : H.Chords A) (D : LeafDifferential A C)
  (hv : ∀ x z, V.v x z = D.coord x z - D.coord x x)
  (hr : V.Recenter) (hc : H.DiagonalControl) (h11 : C.Equation11)
  (hs : H.HolonomyScale N U δ)
  {x y : M} {z : OrbitLeaf A x} {F : OrbitLeaf A x → OrbitLeaf A y}
  {c : OpenPartialHomeomorph E (OrbitLeaf A x)}
  {d : OpenPartialHomeomorph E (OrbitLeaf A y)}
  {j l : ℕ}

include hv hr hc h11 hs

private theorem backward_secants
    (hF : ContinuousAt F z)
    (hleg : ∀ᶠ p in 𝓝 z, Reach (power f N).symm U.θ δ
      ((power f N).symm^[j] p.pt) ((power f N).symm^[l] (F p).pt))
    {T : E ≃L[ℝ] E}
    (hT : Tendsto (fun n => (H.approx N ((power f N).symm^[j] z.pt)
      ((power f N).symm^[l] (F z).pt) n).toContinuousLinearMap)
      atTop (𝓝 T.toContinuousLinearMap))
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ p : OrbitLeaf A x × OrbitLeaf A x in 𝓝 (z,z),
      let a := fun q => D.coord (back A x j z).pt (back A x j q).pt
      let b := fun q => D.coord (back A y l (F z)).pt (back A y l (F q)).pt
      ‖b p.1 - b p.2 - T (a p.1 - a p.2)‖ ≤ ε * ‖a p.1 - a p.2‖ := by
  let G := (back A y l) ∘ F ∘ (back A x j).symm
  have e (q : OrbitLeaf A x) : G (back A x j q) = back A y l (F q) := by
    simp only [G,comp_apply,Homeomorph.symm_apply_apply]
  have hg : ContinuousAt G (back A x j z) := by
    apply (back A y l).continuous.continuousAt.comp
    apply ContinuousAt.comp _ (back A x j).symm.continuous.continuousAt
    rwa [Homeomorph.symm_apply_apply]
  have hshort : ∀ᶠ p in 𝓝 (back A x j z),
      Reach (power f N).symm U.θ δ p.pt (G p).pt := by
    have hp := (back A x j).symm.continuous.tendsto (back A x j z)
    rw [Homeomorph.symm_apply_apply] at hp
    filter_upwards [hp.eventually hleg] with p h
    rw [← back_pt j ((back A x j).symm p),Homeomorph.apply_symm_apply,
      ← back_pt l (F _)] at h
    exact h
  have hT' : Tendsto (fun n => (H.approx N (back A x j z).pt
      (G (back A x j z)).pt n).toContinuousLinearMap) atTop (𝓝 T.toContinuousLinearMap) := by
    simp only [e,back_pt]; exact hT
  have hh := V.strict_on_leaf D hv hr h11 hc hs.2.1 hs.1 hg hshort hT' ε he
  have hz := (back A x j).continuous.tendsto z
  filter_upwards [(hz.prodMap_nhds hz).eventually hh] with p h
  simpa only [Prod.map_fst,Prod.map_snd,e] using h

/-- The derivative in the endpoint charts and bounds on that same
derivative after stripping off the two long orbit products. The
normalization is exactly the one used by a rescaled patch. -/
theorem transport_derivative
    (hF : ContinuousAt F z)
    (hleg : ∀ᶠ p in 𝓝 z, Reach (power f N).symm U.θ δ
      ((power f N).symm^[j] p.pt) ((power f N).symm^[l] (F p).pt))
    (hsrc : D.TangentChart z c) (hdst : D.TangentChart (F z) d) :
    ∃ T : E ≃L[ℝ] E, HasStrictFDerivAt (d.symm ∘ F ∘ c) T.toContinuousLinearMap 0 ∧
      let X := C.block N j ((power f N).symm^[j] z.pt)
      let Y := C.block N l ((power f N).symm^[l] (F z).pt)
      let S := X.trans (T.trans Y.symm)
      distortion S ≤ 2 ∧ ‖S.symm.toContinuousLinearMap‖ ≤ 2 := by
  obtain ⟨S,hS,hd,hi⟩ := hs.2.2 _ _ hleg.self_of_nhds
  let X := C.block N j ((power f N).symm^[j] z.pt)
  let Y := C.block N l ((power f N).symm^[l] (F z).pt)
  let T := (X.symm.trans S).trans Y
  refine ⟨T,?_,?_⟩
  · have ht := hF.tendsto.comp hsrc.tendsto
    have e : (F ∘ c) 0 = F z := by rw [comp_apply,hsrc.2.1]
    refine hdst.push (T := S.toContinuousLinearMap.comp X.symm.toContinuousLinearMap)
      ht e l ?_
    refine strict_through_chords (hsrc.pull j) ?_
    intro ε he
    exact (hsrc.tendsto.prodMap_nhds hsrc.tendsto).eventually
      (V.backward_secants D hv hr hc h11 hs hF hleg hS ε he)
  · have e : X.trans (T.trans Y.symm) = S := by
      ext v
      simp only [T,ContinuousLinearEquiv.trans_apply,ContinuousLinearEquiv.symm_apply_apply]
    change distortion (X.trans (T.trans Y.symm)) ≤ 2 ∧
      ‖(X.trans (T.trans Y.symm)).symm.toContinuousLinearMap‖ ≤ 2
    rw [e]
    exact ⟨hd,hi⟩

end Chords
end OneSided.Cocycle.StepCharts
