module

public import OneSided.MalcevRepJacobian
public import Mathlib.MeasureTheory.Group.FundamentalDomain

/-!
# Normalized two-sided Haar measure in Malcev coordinates

Lebesgue measure in the triangular coordinates is invariant under both
left and right translations. The half-open unit cube is a measurable
fundamental domain of measure one for the integral lattice.
-/

@[expose] public section
noncomputable section
namespace OneSided.MalcevRep
open Function Set MeasureTheory

variable {n : ℕ}

theorem cube_pi (n : ℕ) : cube n = univ.pi (fun _ : Fin n => Ico (0:ℝ) 1) := by
  ext x
  simp [cube,Set.mem_pi]

theorem cube_measurable (n : ℕ) : MeasurableSet (cube n) := by
  rw [cube_pi]
  exact MeasurableSet.univ_pi (fun _ => measurableSet_Ico)

theorem volume_cube (n : ℕ) : volume (cube n) = 1 := by
  rw [cube_pi,volume_pi,Measure.pi_pi]
  simp [Real.volume_Ico]

theorem Tri.measurePreserving_poly {f : Vec n → Vec n} (h : Tri f) (hf : PMap f) :
    MeasurePreserving f := by
  obtain ⟨_,_,_,hi⟩ := h.polynomial_inverse hf
  exact h.measurePreserving (hf.smooth.differentiable one_ne_zero) hi.surjective

namespace Point

variable (M : RealLaw n)

instance : T2Space (Point M) := (coords M).isEmbedding.t2Space
instance : MeasurableSpace (Point M) := borel (Point M)
instance : BorelSpace (Point M) := ⟨rfl⟩

/-- Lebesgue measure transported by the coordinate parametrization. -/
def haar : Measure (Point M) := Measure.map (coords M).symm volume

theorem map_haar {f : Vec n → Vec n} (hf : MeasurePreserving f)
    {g : Point M → Point M} (hg : Continuous g)
    (he : g ∘ (coords M).symm = (coords M).symm ∘ f) :
    Measure.map g (haar M) = haar M := by
  have hm := (coords M).symm.continuous.measurable
  unfold haar
  rw [Measure.map_map hg.measurable hm,he,← Measure.map_map hm hf.measurable,hf.map_eq]

instance : (haar M).IsHaarMeasure where
  lt_top_of_isCompact := by
    intro K hK
    rw [haar,Measure.map_apply (coords M).symm.continuous.measurable hK.measurableSet]
    exact ((coords M).symm.isClosedEmbedding.isCompact_preimage hK).measure_lt_top
  open_pos U hU hne := by
    rw [haar,Measure.map_apply (coords M).symm.continuous.measurable hU.measurableSet]
    exact (hU.preimage (coords M).symm.continuous).measure_ne_zero volume
      (hne.preimage (coords M).symm.surjective)
  map_mul_left_eq_self g :=
    map_haar M ((M.right g.val).measurePreserving_poly
      (M.poly.comp ((PMap.const _).pair PMap.id))) (continuous_const.mul continuous_id) rfl

instance : (haar M).IsMulRightInvariant where
  map_mul_right_eq_self g :=
    map_haar M ((M.left g.val).measurePreserving_poly
      (M.poly.comp (PMap.id.pair (PMap.const _)))) (continuous_id.mul continuous_const) rfl

/-- Half-open unit cube in group coordinates. -/
def domain : Set (Point M) := (coords M) ⁻¹' cube n

theorem measurable_domain : MeasurableSet (domain M) :=
  (cube_measurable n).preimage (coords M).continuous.measurable

theorem haar_domain : haar M (domain M) = 1 := by
  rw [haar,Measure.map_apply (coords M).symm.continuous.measurable (measurable_domain M)]
  exact volume_cube n

theorem fundamental (N : Subgroup (Point M)) (hN : (N : Set (Point M)) =
    Point.val ⁻¹' {x : Vec n | Integral x}) :
    IsFundamentalDomain N (domain M) (haar M) :=
  IsFundamentalDomain.mk' (measurable_domain M).nullMeasurableSet (reduce N hN)

end Point

theorem Coordinates.fundamental {Γ : Type*} [Group Γ]
    (C : Coordinates (⊤ : Subgroup Γ)) :
    IsFundamentalDomain C.embed.range (Point.domain C.realLaw) (Point.haar C.realLaw) ∧
      Point.haar C.realLaw (Point.domain C.realLaw) = 1 :=
  ⟨Point.fundamental _ _ C.embed_range,Point.haar_domain _⟩

end OneSided.MalcevRep
