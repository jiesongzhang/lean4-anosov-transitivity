module

public import OneSided.GraphFrames
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# Borel stable graphs from measurable ambient chart evaluations

Code each small forward orbit by a sequence in the model box. The
one-step equations are Borel and initial horizontal projection is
injective by uniqueness for the cross equations. Lusin–Souslin then
recovers the image of the initial point as a Borel function of the
center and the horizontal parameter. No inverse chart or choice of
solutions is required to be measurable.
-/

@[expose] public section

open Metric Set Topology MeasureTheory Function

namespace OneSided

variable {M : Type} [MetricSpace M] [MeasurableSpace M] [BorelSpace M]
  {g : M ≃ₜ M}

namespace CrossCharts

variable {S U : Type} [MetricSpace S] [MetricSpace U]
  [CompactSpace S] [CompactSpace U] [CompactSpace M]
  [MeasurableSpace S] [MeasurableSpace U] [BorelSpace S] [BorelSpace U]
  (C : CrossCharts g S U)

/-- Recover a central image from its orbit equations on a Borel domain.
The extension agrees for every trajectory contained in the domain. -/
theorem borel_image {s : Set (S × U)} (hs : MeasurableSet s)
    (hc : ∀ z ∈ s, Measurable (fun x => C.φ x z)) :
    ∃ F : M × S → M, Measurable F ∧
      ∀ (x : M) (p : ℕ → S × U), C.Follows x p → (∀ n, p n ∈ s) →
        F (x,(p 0).1) = C.φ x (p 0) := by
  let : StandardBorelSpace s := hs.standardBorel
  have hφ : Measurable (fun p : s × M => C.φ p.2 p.1.val) := by
    apply measurable_uncurry_of_continuous_of_measurable (u := fun z : s => fun x => C.φ x z.val)
    · intro x
      have hl : LipschitzWith ⟨C.A,C.posA.le⟩ (C.φ x) :=
        LipschitzWith.of_dist_le_mul (C.chart x)
      exact hl.continuous.comp continuous_subtype_val
    · exact fun z => hc z.val z.property
  let a (n : ℕ) (p : M × (ℕ → s)) := C.φ (g^[n] p.1) (p.2 n).val
  have hm (n : ℕ) : Measurable (a n) := by
    have hq : Measurable (fun p : M × (ℕ → s) => (p.2 n,g^[n] p.1)) :=
      ((measurable_pi_apply n).comp measurable_snd).prodMk
        ((g.continuous.iterate n).measurable.comp measurable_fst)
    exact hφ.comp hq
  let D := {p : M × (ℕ → s) | ∀ n, g (a n p) = a (n+1) p}
  have hD : MeasurableSet D := by
    unfold D
    rw [ofPred_forall]
    exact MeasurableSet.iInter (fun n =>
      measurableSet_eq_fun (g.continuous.measurable.comp (hm n)) (hm (n+1)))
  let : StandardBorelSpace D := hD.standardBorel
  let k (p : D) : M × S := (p.val.1, (p.val.2 0).val.1)
  have hk : Measurable k := (measurable_fst.comp measurable_subtype_coe).prodMk
    (measurable_fst.comp (measurable_subtype_coe.comp
      ((measurable_pi_apply 0).comp (measurable_snd.comp measurable_subtype_coe))))
  have hi : Injective k := by
    rintro ⟨⟨x,p⟩,hp⟩ ⟨⟨y,q⟩,hq⟩ h
    obtain ⟨rfl,he⟩ := Prod.mk.inj h
    obtain ⟨P,_,_,hu,_,_⟩ := C.forward_graph x
    have hp' := hu (fun n => (p n).val) hp
    have hq' := hu (fun n => (q n).val) hq
    change (p 0).val.1 = (q 0).val.1 at he
    rw [he] at hp'
    exact Subtype.ext (Prod.ext rfl (funext (fun n =>
      Subtype.ext (congrFun (hp'.symm.trans hq') n))))
  let b (p : D) := a 0 p.val
  have hb : Measurable b := (hm 0).comp measurable_subtype_coe
  refine ⟨extend k b Prod.fst, (hk.measurableEmbedding hi).measurable_extend hb measurable_fst,?_⟩
  intro x p hp hs'
  let q : D := ⟨(x,fun n => ⟨p n,hs' n⟩),hp⟩
  exact hi.extend_apply b Prod.fst q

end CrossCharts

namespace BlockCharts

variable {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {B : BlockCharts g E V}

/-- Borel dependence on the center for each fixed small input. -/
def BorelGerm (B : BlockCharts g E V) : Prop :=
  ∃ r > (0 : ℝ), ∀ z ∈ ball (0 : E × V) r, Measurable (fun x => B.φ x z)

namespace StableModel

variable [CompactSpace M] [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
  [MeasurableSpace E] [BorelSpace E] (P : B.StableModel)

/-- The graph agrees with a jointly Borel map for all small horizontal
inputs. No assumptions on the extension of the graph away from the box
are needed. -/
theorem borel_point (h : B.BorelGerm) :
    ∃ r > (0 : ℝ), ∃ G : M × E → M, Measurable G ∧
      ∀ x s, s ∈ ball 0 r → G (x,s) = P.point x s := by
  let := borel V
  let : BorelSpace V := ⟨rfl⟩
  let : ProperSpace V := FiniteDimensional.proper ℝ _
  let : ProperSpace E := FiniteDimensional.proper ℝ _
  obtain ⟨t,ht,hφ⟩ := h
  obtain ⟨R,hR,C,_,he,_,_,_⟩ := B.boxes_spec
  let ι (z : ClosedBox E V R) := (z.1.val,z.2.val)
  have hi : Continuous ι :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)
  let D := ι ⁻¹' ball 0 t
  have hm : MeasurableSet D := hi.measurable measurableSet_ball
  have hu (z : ClosedBox E V R) (hz : z ∈ D) : Measurable (fun x => C.φ x z) := by
    simp only [he]
    exact hφ _ hz
  obtain ⟨F,hF,hp⟩ := C.borel_image hm hu
  let k := extend (Subtype.val : closedBall (0 : E) R → E) id (fun _ => C.o.1)
  have hk : Measurable k := (MeasurableEmbedding.subtype_coe measurableSet_closedBall).measurable_extend
    measurable_id measurable_const
  let r := min (min P.R R) t
  refine ⟨r,lt_min (lt_min P.pos hR) ht,fun p => F (p.1,k p.2),
    hF.comp (measurable_fst.prodMk (hk.comp measurable_snd)),?_⟩
  intro x s hs
  rw [mem_ball,dist_zero_right] at hs
  have hr := (lt_min_iff.mp hs).1
  have hs' := (lt_min_iff.mp hr).1
  have hw (n) : dist (P.traj x s n) 0 < r := by
    have h₁ := P.compare x s 0 hs'.le (by rw [norm_zero]; exact P.pos.le) n
    rw [P.center,dist_zero_right s] at h₁
    exact h₁.trans_lt ((mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ P.nonneg P.lt.le)).trans_lt hs)
  have hw' (n) : dist (P.traj x s n) 0 ≤ R :=
    (lt_min_iff.mp (lt_min_iff.mp (hw n)).1).2.le
  let p (n : ℕ) : ClosedBox E V R :=
    (⟨(P.traj x s n).1,mem_closedBall.mpr ((le_max_left _ _).trans (hw' n))⟩,
     ⟨(P.traj x s n).2,mem_closedBall.mpr ((le_max_right _ _).trans (hw' n))⟩)
  have hf : C.Follows x p := by
    intro n
    rw [he,he]
    exact P.follows x s n
  have hD (n) : p n ∈ D := mem_ball.mpr (lt_min_iff.mp (hw n)).2
  have hk' : k s = (p 0).1 := by
    have heq : (p 0).1.val = s := P.horizontal x s hs'.le
    rw [← heq]
    exact Subtype.val_injective.extend_apply id (fun _ => C.o.1) (p 0).1
  change F (x,k s) = _
  rw [hk',hp x p hf hD,he]
  rfl

end StableModel
end BlockCharts
end OneSided
