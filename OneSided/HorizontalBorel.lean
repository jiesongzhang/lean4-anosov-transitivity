module

public import OneSided.ConjugateLift
public import OneSided.BorelRotation

/-!
# Borel stable graphs using horizontal labels alone

On a small forward core the horizontal coordinate determines the
endpoint. The inverse of this Borel injection is a measurable graph
parametrization without using a measurable vertical lift. The criterion
can therefore be applied in a frame selected by countable approximation.
-/

@[expose] public section
open Function Filter Metric Set Topology MeasureTheory
open scoped NNReal
namespace OneSided.BlockCharts.StableModel

variable {M E V : Type} [MetricSpace M] [CompactSpace M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E]
  {f : M ≃ₜ M} {B B' : BlockCharts f E V}
  (P : B.StableModel)

/-- Borel measurability near the diagonal of only the horizontal
components of the selected lifts. -/
def BorelHorizontal : Prop :=
  ∃ r > (0 : ℝ), ∃ F : M × M → E, Measurable F ∧
    ∀ x z, dist x z < r → F (x,z) = (P.coord x z).1

/-- The natural codomain of the inverse label map is a Borel set of
orbit pairs. No auxiliary measure on the orbit leaf is required. -/
theorem borel_from_horizontal (h : P.BorelHorizontal) :
    ∃ r > (0 : ℝ), ∃ G : M × E → M, Measurable G ∧
      ∀ x s, s ∈ ball 0 r → G (x,s) = P.point x s := by
  obtain ⟨r,hr,F,hF,hc⟩ := h
  let d := min r P.ρ
  have hd : 0 < d := lt_min hr P.radius
  let D := {p : M × M | ∀ i : ℕ, dist (f^[i] p.1) (f^[i] p.2) < d}
  have hD : MeasurableSet D := by
    unfold D
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt
      (((f.continuous.iterate i).measurable.comp measurable_fst).dist
        ((f.continuous.iterate i).measurable.comp measurable_snd)) measurable_const
  let : StandardBorelSpace D := hD.standardBorel
  have hi (p : D) : P.point p.val.1 (F p.val) = p.val.2 := by
    have hl (i) := (p.property i).trans_le (min_le_right _ _)
    have he : F p.val = (P.coord p.val.1 p.val.2).1 :=
      hc _ _ ((p.property 0).trans_le (min_le_left _ _))
    rw [he,point,graph,P.identify _ _ hl]
    exact (P.lift _ _ (hl 0)).1
  let k (p : D) := (p.val.1,F p.val)
  have hk : Measurable k := (measurable_fst.comp measurable_subtype_coe).prodMk
    (hF.comp measurable_subtype_coe)
  let b (p : D) := p.val.2
  have hb : Measurable b := measurable_snd.comp measurable_subtype_coe
  have hinj : Injective k := by
    intro p q hpq
    have he := congrArg (fun a : M × E => P.point a.1 a.2) hpq
    have h₁ := congrArg Prod.fst hpq
    exact Subtype.ext (Prod.ext h₁ ((hi p).symm.trans (he.trans (hi q))))
  obtain ⟨s,hs,ha⟩ := P.point_stays hd
  obtain ⟨t,ht,hu⟩ := P.point_coord
  refine ⟨min s t,lt_min hs ht,extend k b Prod.fst,
    (hk.measurableEmbedding hinj).measurable_extend hb measurable_fst,fun x v hv => ?_⟩
  let p : D := ⟨(x,P.point x v),ha x v (ball_subset_ball (min_le_left _ _) hv)⟩
  have he : k p = (x,v) := Prod.ext rfl
    ((hc x (P.point x v) ((p.property 0).trans_le (min_le_left _ _))).trans
      (hu x v (ball_subset_ball (min_le_right _ _) hv)))
  exact (congrArg (extend k b Prod.fst) he).symm.trans (hinj.extend_apply b Prod.fst p)

end OneSided.BlockCharts.StableModel

namespace OneSided.BlockCharts.HolderChords

variable {M E V : Type} [MetricSpace M] [CompactSpace M] [Nonempty M]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E] [BorelSpace E]
  {f : M ≃ₜ M} {B : BlockCharts f E V} {J : M → M → E ≃ₗᵢ[ℝ] E}

theorem borel_conjugate (G : B.HolderChords J) (P : B.StableModel) :
    ∃ O : M → E ≃ₗᵢ[ℝ] E, ∀ Q : (B.conjugate O).StableModel, Q.BorelHorizontal := by
  obtain ⟨O,r,hr,F,hF,h⟩ := G.exists_borel_rotation P
  refine ⟨O,fun Q => ?_⟩
  obtain ⟨d,hd,hc⟩ := G.conjugate_coord O P Q
  refine ⟨min r d,lt_min hr hd,F,hF,fun x z hz => ?_⟩
  exact (h x z (lt_min_iff.mp hz).1).trans (hc x z (lt_min_iff.mp hz).2).symm

end OneSided.BlockCharts.HolderChords
