module

public import OneSided.ChartVolume

/-!
# Borel realizations of chart germs

A parametrization can be specified only on the moving chart domains.
The inverse in the total space is Borel by the Lusin–Souslin theorem.
-/

@[expose] public section

open Metric Set Topology MeasureTheory Function Filter
open scoped NNReal ENNReal

namespace OneSided

variable {S : Type} [MetricSpace S] [MeasurableSpace S]
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- Centered, nearly isometric charts, with a Borel choice of frame.
Only forward parametrizations require Borel data. -/
structure FrameGerms (c : S → OpenPartialHomeomorph E S) (ρ : ℝ) where
  radius : 0 < ρ
  center : ∀ x, c x 0 = x
  source : ∀ x, ball 0 (4 * ρ) ⊆ (c x).source
  target : ∀ x, ball x (4 * ρ) ⊆ (c x).target
  param : ∀ x, LipschitzOnWith (33/32) (c x) (c x).source
  coord : ∀ x, LipschitzOnWith (33/32) (c x).symm (c x).target
  A : S → E → E ≃L[ℝ] E
  transition : ∀ x z, z ∈ (c x).source →
    HasStrictFDerivAt ((c (c x z)).symm ∘ c x) (A x z).toContinuousLinearMap z
  domain : MeasurableSet {p : S × E | p.2 ∈ (c p.1).source}
  param_borel : ∃ F : S × E → S, Measurable F ∧ ∀ x z, z ∈ (c x).source → F (x,z) = c x z

namespace FrameGerms

open scoped Classical

variable (c : S → OpenPartialHomeomorph E S)

/-- Extend the parametrization by the center and the coordinates by zero
off the respective domains. -/
noncomputable def realize (x : S) : OpenPartialHomeomorph E S where
  toFun := fun z => if z ∈ (c x).source then c x z else x
  invFun := fun y => if y ∈ (c x).target then (c x).symm y else 0
  source := (c x).source
  target := (c x).target
  map_source' := by
    intro z hz
    rw [ite_eq_left hz]
    exact (c x).map_source hz
  map_target' := by
    intro y hy
    rw [ite_eq_left hy]
    exact (c x).map_target hy
  left_inv' := by
    intro z hz
    simp only [ite_eq_left hz,ite_eq_left ((c x).map_source hz),(c x).left_inv hz]
  right_inv' := by
    intro y hy
    simp only [ite_eq_left hy,ite_eq_left ((c x).map_target hy),(c x).right_inv hy]
  continuousOn_toFun := (c x).continuousOn.congr (fun _ hz => ite_eq_left hz)
  continuousOn_invFun := (c x).symm.continuousOn.congr (fun _ hy => ite_eq_left hy)
  open_source := (c x).open_source
  open_target := (c x).open_target

omit [MeasurableSpace S] [InnerProductSpace ℝ E] [MeasurableSpace E] in
theorem realize_apply (x : S) {z : E} (hz : z ∈ (c x).source) : realize c x z = c x z :=
  ite_eq_left hz

omit [MeasurableSpace S] [InnerProductSpace ℝ E] [MeasurableSpace E] in
theorem realize_symm (x : S) {y : S} (hy : y ∈ (c x).target) :
    (realize c x).symm y = (c x).symm y :=
  ite_eq_left hy

variable {c} {ρ : ℝ} (H : FrameGerms c ρ)

include H in
theorem param_realized : Measurable (fun p : S × E => realize c p.1 p.2) := by
  obtain ⟨F,hF,he⟩ := H.param_borel
  have hh : (fun p : S × E => realize c p.1 p.2) =
      {p : S × E | p.2 ∈ (c p.1).source}.piecewise F Prod.fst := by
    funext p
    by_cases hp : p.2 ∈ (c p.1).source
    · simpa [Set.piecewise,hp] using (realize_apply c p.1 hp).trans (he _ _ hp).symm
    · simpa [Set.piecewise,hp] using (show realize c p.1 p.2 = p.1 from ite_eq_right hp)
  rw [hh]
  exact Measurable.piecewise H.domain hF measurable_fst

variable [BorelSpace S] [ProperSpace S] [BorelSpace E] [FiniteDimensional ℝ E]

include H in
/-- Joint Borel measurability of the inverse follows from the forward
parametrization. On the total domain remember both center and point. -/
theorem coord_realized : Measurable (fun p : S × S => (realize c p.1).symm p.2) := by
  let D := {p : S × E | p.2 ∈ (c p.1).source}
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  let : StandardBorelSpace D := H.domain.standardBorel
  let k (p : D) := (p.val.1, realize c p.val.1 p.val.2)
  have hm : Measurable k :=
    (measurable_fst.comp measurable_subtype_coe).prodMk (H.param_realized.comp measurable_subtype_coe)
  have hi : Injective k := by
    rintro ⟨⟨x,z⟩,hz⟩ ⟨⟨y,w⟩,hw⟩ h
    obtain ⟨rfl,he⟩ := Prod.mk.inj h
    exact Subtype.ext (Prod.ext rfl ((realize c x).injOn hz hw he))
  let v (p : D) := p.val.2
  have hv : Measurable v := measurable_snd.comp measurable_subtype_coe
  have he : (fun p : S × S => (realize c p.1).symm p.2) = extend k v (fun _ => 0) := by
    funext p
    by_cases hp : p.2 ∈ (c p.1).target
    · let q : D := ⟨(p.1,(realize c p.1).symm p.2),(realize c p.1).map_target hp⟩
      have hk : k q = p := Prod.ext rfl ((realize c p.1).right_inv hp)
      exact ((hi.extend_apply v (fun _ => 0) q).symm).trans (congrArg _ hk)
    · have hk : ¬ ∃ q, k q = p := by
        rintro ⟨q,rfl⟩
        exact hp ((realize c q.val.1).map_source q.property)
      rw [extend_apply' _ _ _ hk]
      exact ite_eq_right hp
  rw [he]
  exact (hm.measurableEmbedding hi).measurable_extend hv measurable_const

/-- The extensions preserve the same transition derivatives since they
only change the charts off their open domains. -/
noncomputable def frames : LeafFrames (realize c) ρ where
  radius := H.radius
  center := fun x => (realize_apply c x (H.source x
    (mem_ball_self (by linarith [H.radius])))).trans (H.center x)
  source := H.source
  target := H.target
  param := by
    intro x z hz w hw
    rw [realize_apply c x hz,realize_apply c x hw]
    exact H.param x hz hw
  coord := by
    intro x z hz w hw
    rw [realize_symm c x hz,realize_symm c x hw]
    exact H.coord x hz hw
  A := H.A
  transition := by
    intro x z hz
    rw [realize_apply c x hz]
    apply (H.transition x z hz).congr_of_eventuallyEq
    have ht := H.target (c x z) (mem_ball_self (by linarith [H.radius]))
    filter_upwards [(c x).open_source.eventually_mem hz,
      ((c x).continuousAt hz).tendsto.eventually ((c (c x z)).open_target.eventually_mem ht)]
      with v hv hw
    rw [comp_apply,comp_apply,realize_apply c x hv,realize_symm _ _ hw]
  param_borel := H.param_realized
  coord_borel := H.coord_realized


omit [MeasurableSpace S] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace S]
  [ProperSpace S] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem param_germ (c : S → OpenPartialHomeomorph E S) (x : S) {z : E}
    (hz : z ∈ (c x).source) : ⇑(realize c x) =ᶠ[𝓝 z] c x :=
  ((c x).open_source.eventually_mem hz).mono (fun _ hv => realize_apply c x hv)

omit [MeasurableSpace S] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace S]
  [ProperSpace S] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem coord_germ (c : S → OpenPartialHomeomorph E S) (x : S) {y : S}
    (hy : y ∈ (c x).target) : ⇑(realize c x).symm =ᶠ[𝓝 y] (c x).symm :=
  ((c x).open_target.eventually_mem hy).mono (fun _ hv => realize_symm c x hv)

end FrameGerms
end OneSided
