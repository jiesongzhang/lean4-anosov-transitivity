module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Inversion with the center as parameter

Invert the map sending a pair of endpoints to the first endpoint and
their logarithmic displacement. The inverse depends smoothly on both
the base coordinate and the displacement. Keeping the parameter in
the inverse theorem also gives the required identities jointly.
-/

@[expose] public section
noncomputable section
open Function Filter Set Topology
open scoped ContDiff
namespace OneSided.LocalAddition

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

structure InverseAt (L P : W × W → W) (u : W) : Prop where
  center : P (u,0) = u
  smooth : ContDiffAt ℝ 2 P (u,0)
  left : ∀ᶠ t in 𝓝 (u,u), P (t.1,L t) = t.2
  right : ∀ᶠ t in 𝓝 (u,(0 : W)), L (t.1,P t) = t.2

theorem joint_invertible [FiniteDimensional ℝ W] {L : W × W → W} {u : W}
    (hs : ContDiffAt ℝ 2 L (u,u))
    (hd : HasFDerivAt (fun v => L (u,v)) (ContinuousLinearMap.id ℝ W) u) :
    ∃ A : (W × W) ≃L[ℝ] (W × W),
      HasFDerivAt (fun t : W × W => (t.1,L t)) (A : W × W →L[ℝ] W × W) (u,u) := by
  let D := fderiv ℝ L (u,u)
  have h : HasFDerivAt L D (u,u) := (hs.differentiableAt (by norm_num)).hasFDerivAt
  have he : D.comp (ContinuousLinearMap.inr ℝ W W) = ContinuousLinearMap.id ℝ W :=
    (h.comp u (hasFDerivAt_prodMk_right u u)).unique hd
  have hv (v : W) : D (0,v) = v := DFunLike.congr_fun he v
  let B := (ContinuousLinearMap.fst ℝ W W).prod D
  have hi : Injective B := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨a,b⟩ h
    have ha : a = 0 := congrArg Prod.fst h
    have hb : D (a,b) = 0 := congrArg Prod.snd h
    rw [ha,hv] at hb
    rw [ha,hb]
    rfl
  let A := LinearEquiv.ofBijective B.toLinearMap
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩
  exact ⟨A.toContinuousLinearEquiv,hasFDerivAt_fst.prodMk h⟩

theorem inverse_family [FiniteDimensional ℝ W] {L : W × W → W} {u : W}
    (hz : ∀ᶠ v in 𝓝 u, L (v,v) = 0)
    (hs : ContDiffAt ℝ 2 L (u,u))
    (hd : HasFDerivAt (fun v => L (u,v)) (ContinuousLinearMap.id ℝ W) u) :
    ∃ P : W × W → W, ∀ᶠ v in 𝓝 u, InverseAt L P v := by
  let F (t : W × W) := (t.1,L t)
  have hf : ContDiffAt ℝ 2 F (u,u) := contDiffAt_fst.prodMk hs
  have hu : F (u,u) = (u,0) := Prod.ext rfl hz.self_of_nhds
  obtain ⟨A,hA⟩ := joint_invertible hs hd
  have hn : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  let T := hf.localInverse hA hn
  have hT : ContDiffAt ℝ 2 T (u,0) := hu ▸ hf.to_localInverse hA hn
  have hl : ∀ᶠ t in 𝓝 (u,u), T (F t) = t := (hf.hasStrictFDerivAt hA hn).eventually_left_inverse
  have hr : ∀ᶠ t in 𝓝 (u,(0 : W)), F (T t) = t := by
    rw [← hu]
    exact (hf.hasStrictFDerivAt hA hn).eventually_right_inverse
  let P := fun t => (T t).2
  have hP : ContDiffAt ℝ 2 P (u,0) := contDiffAt_snd.comp _ hT
  have h₁ := (continuous_id.prodMk continuous_id).tendsto u
  have h₂ := (continuous_id.prodMk (continuous_const (y := (0 : W)))).tendsto u
  refine ⟨P,?_⟩
  filter_upwards [hz,h₁.eventually (eventually_eventually_nhds.mpr hl),
    h₂.eventually (eventually_eventually_nhds.mpr hr),
    h₂.eventually (hP.eventually (by norm_num))] with v hv hvl hvr hvs
  refine ⟨?_,hvs,?_,?_⟩
  · have e : T (v,L (v,v)) = (v,v) := hvl.self_of_nhds
    rw [hv] at e
    exact congrArg Prod.snd e
  · exact hvl.mono (fun _ ht => congrArg Prod.snd ht)
  · filter_upwards [hvr] with t ht
    have he : t.1 = (T t).1 := (congrArg Prod.fst ht.symm : t.1 = (F (T t)).1)
    rw [he]
    exact congrArg Prod.snd ht

theorem InverseAt.section_derivative {L P : W × W → W} {u : W}
    (h : InverseAt L P u) (hd : HasFDerivAt (fun v => L (u,v)) (ContinuousLinearMap.id ℝ W) u) :
    HasFDerivAt (fun v => P (u,v)) (ContinuousLinearMap.id ℝ W) 0 := by
  have hp : ContDiffAt ℝ 2 (fun v => P (u,v)) 0 :=
    h.smooth.comp (f := fun v => (u,v)) _ (contDiffAt_const.prodMk contDiffAt_id)
  let A := fderiv ℝ (fun v => P (u,v)) 0
  have ha : HasFDerivAt (fun v => P (u,v)) A 0 := (hp.differentiableAt (by norm_num)).hasFDerivAt
  have hd' : HasFDerivAt (fun v => L (u,v)) (ContinuousLinearMap.id ℝ W) (P (u,0)) := by
    rwa [h.center]
  have h₁ := hd'.comp 0 ha
  rw [ContinuousLinearMap.id_comp] at h₁
  have he : id =ᶠ[𝓝 (0 : W)] (fun v => L (u,v)) ∘ (fun v => P (u,v)) := by
    filter_upwards [((continuous_const (y := u)).prodMk continuous_id).continuousAt.eventually
      h.right] with v hv
    exact hv.symm
  exact ((h₁.congr_of_eventuallyEq he).unique (hasFDerivAt_id _)) ▸ ha

end OneSided.LocalAddition
