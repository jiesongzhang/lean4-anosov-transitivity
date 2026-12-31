module

public import OneSided.HolonomyBracket
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-!
# Passing through the endpoint charts

At intermediate leaves the differential uses only centered coordinates.
The two outer charts need to have identity derivative in those
coordinates. This suffices to compute the inverse product at the source
and the forward product at the target, without choosing charts at the
intermediate times.
-/

@[expose] public section
open Filter Function Set Topology Asymptotics

namespace OneSided

variable {M E : Type} [MetricSpace M] [CompactSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {f : M ≃ₜ M} {N : ℕ}
  {C : Cocycle (⇑f) E} {A : PathAtlas (power f N)} {x : M}

namespace LeafDifferential

variable (D : LeafDifferential A C)

/-- Compatibility of a centered chart with the fixed choice of linear
coordinates at the point. This condition concerns a single leaf only. -/
def TangentChart (z : OrbitLeaf A x) (c : OpenPartialHomeomorph E (OrbitLeaf A x)) : Prop :=
  0 ∈ c.source ∧ c 0 = z ∧
    HasStrictFDerivAt (fun u => D.coord z.pt (c u).pt) (ContinuousLinearMap.id ℝ E) 0

theorem tangentChart_of_eq {z : OrbitLeaf A x} {c : OpenPartialHomeomorph E (OrbitLeaf A x)}
    (h₀ : 0 ∈ c.source) (hz : c 0 = z)
    (h : ∀ᶠ p in 𝓝 z, c.symm p = D.coord z.pt p.pt - D.coord z.pt z.pt) :
    D.TangentChart z c := by
  refine ⟨h₀,hz,?_⟩
  have hc : Tendsto c (𝓝 0) (𝓝 z) := hz ▸ (c.continuousAt h₀).tendsto
  apply ((hasStrictFDerivAt_id (𝕜 := ℝ) (0 : E)).add_const (D.coord z.pt z.pt)).congr_of_eventuallyEq
  filter_upwards [hc.eventually h,c.eventually_left_inverse h₀] with u hu hu'
  rw [hu'] at hu
  exact (sub_eq_iff_eq_add.mp hu.symm).symm

open OrbitLeaf

theorem chart_product (j : ℕ) (z : OrbitLeaf A x) :
    ∃ φ : E → E, HasStrictFDerivAt φ
      (C.block N j ((power f N).symm^[j] z.pt)).toContinuousLinearMap
      (D.coord (back A x j z).pt (back A x j z).pt) ∧
    ∀ᶠ p in 𝓝 z, φ (D.coord (back A x j z).pt (back A x j p).pt) = D.coord z.pt p.pt := by
  obtain ⟨φ,hφ,h⟩ := D.product j (back A x j z)
  refine ⟨φ,by rw [back_pt] at hφ ⊢; exact hφ,?_⟩
  filter_upwards [((back A x j).continuous.tendsto z).eventually h] with p hp
  rw [hp,back_pt,back_pt,
    (show LeftInverse (⇑(power f N)) (⇑(power f N).symm) from (power f N).right_inv).iterate j,
    (show LeftInverse (⇑(power f N)) (⇑(power f N).symm) from (power f N).right_inv).iterate j]

namespace TangentChart

variable {D} {z : OrbitLeaf A x} {c : OpenPartialHomeomorph E (OrbitLeaf A x)}
  (hc : D.TangentChart z c)

theorem tendsto (hc : D.TangentChart z c) : Tendsto c (𝓝 0) (𝓝 z) :=
  hc.2.1 ▸ (c.continuousAt hc.1).tendsto

include hc in
theorem pull (j : ℕ) :
    HasStrictFDerivAt (fun u => D.coord (back A x j z).pt (back A x j (c u)).pt)
      (C.block N j ((power f N).symm^[j] z.pt)).symm.toContinuousLinearMap 0 := by
  obtain ⟨φ,hφ,h⟩ := D.chart_product j z
  have hb := ((back A x j).continuous.tendsto z).comp hc.tendsto
  have hg := (D.continuousAt (back A x j z)).tendsto.comp hb
  let X := C.block N j ((power f N).symm^[j] z.pt)
  refine HasStrictFDerivAt.of_comp_of_leftInverse
    (f := φ) (f' := X.toContinuousLinearMap) (f'symm := X.symm.toContinuousLinearMap) ?_ ?_ hc.2.2 ?_ X.symm_apply_apply
  · rw [ContinuousAt,hc.2.1]; exact hg
  · rw [hc.2.1]; exact hφ
  · exact hc.tendsto.eventually h

include hc in
theorem push {P : E → OrbitLeaf A x} {T : E →L[ℝ] E} (hP : Tendsto P (𝓝 0) (𝓝 z))
    (e : P 0 = z) (j : ℕ) (h : HasStrictFDerivAt
      (fun u => D.coord (back A x j z).pt (back A x j (P u)).pt) T 0) :
    HasStrictFDerivAt (c.symm ∘ P)
      ((C.block N j ((power f N).symm^[j] z.pt)).toContinuousLinearMap.comp T) 0 := by
  obtain ⟨φ,hφ,he⟩ := D.chart_product j z
  have hφ' : HasStrictFDerivAt φ
      (C.block N j ((power f N).symm^[j] z.pt)).toContinuousLinearMap
      (D.coord (back A x j z).pt (back A x j (P 0)).pt) := by rwa [e]
  have ht : z ∈ c.target := hc.2.1 ▸ c.map_source hc.1
  have h₀ : c.symm z = 0 := by rw [← hc.2.1,c.left_inv hc.1]
  refine HasStrictFDerivAt.of_comp_of_leftInverse
    (f := fun u => D.coord z.pt (c u).pt) (f' := ContinuousLinearMap.id ℝ E)
    (f'symm := ContinuousLinearMap.id ℝ E) ?_ ?_ (hφ'.comp (f := fun u => D.coord (back A x j z).pt (back A x j (P u)).pt) 0 h) ?_ (fun _ => rfl)
  · rw [ContinuousAt,comp_apply,e]; exact (c.symm.continuousAt ht).tendsto.comp hP
  · rw [comp_apply,e,h₀]; exact hc.2.2
  · filter_upwards [hP.eventually he,hP.eventually (c.eventually_right_inverse ht)]
      with u hu hu'
    simp only [comp_apply,hu,hu']

end TangentChart
end LeafDifferential

/-- Chain rule when the intermediate coordinate map is only present
through its secants. -/
theorem strict_through_chords {a b : E → E} {X T : E →L[ℝ] E}
    (ha : HasStrictFDerivAt a X 0)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ p : E × E in 𝓝 (0,0),
      ‖b p.1 - b p.2 - T (a p.1 - a p.2)‖ ≤ ε * ‖a p.1 - a p.2‖) :
    HasStrictFDerivAt b (T.comp X) 0 := by
  have hs : (fun p : E × E => b p.1 - b p.2 - T (a p.1 - a p.2)) =o[𝓝 (0,0)]
      (fun p => a p.1 - a p.2) := IsLittleO.of_bound h
  have h₁ := hs.trans_isBigO ha.isBigO_sub
  have h₂ := (T.isBigO_comp _ _).trans_isLittleO ha.isLittleO
  apply HasStrictFDerivAt.of_isLittleO
  refine (h₁.add h₂).congr' (Eventually.of_forall ?_) EventuallyEq.rfl
  intro p
  simp only [map_sub T,sub_add_sub_cancel,ContinuousLinearMap.comp_apply]

end OneSided
