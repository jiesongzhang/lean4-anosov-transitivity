module

public import OneSided.UnstableRegular

/-!
# Straightening a family of projections with a common kernel
-/

@[expose] public section
noncomputable section
open Manifold Bundle Function Filter Set Topology
open scoped ContDiff
namespace OneSided.UnstableRegular

open BundleHolder

section Linear
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- This operator takes the image of P onto that of C and is the identity
on their common kernel. -/
def shear (C P : W →L[ℝ] W) : W →L[ℝ] W := 1 + C - P

lemma shear_apply (C P : W →L[ℝ] W) (v : W) :
    shear C P v = v + C v - P v := rfl

lemma common_kernel {C P : W →L[ℝ] W} (hP : P*P = P)
    (hk : ∀ v, C v = 0 ↔ P v = 0) (v : W) : C (P v) = C v := by
  rw [← sub_eq_zero,← map_sub,hk,map_sub]
  have hh : P (P v) = P v := congrArg (fun T : W →L[ℝ] W => T v) hP
  rw [hh,sub_self]

lemma shear_inverse {C P : W →L[ℝ] W} (hC : C*C = C) (hP : P*P = P)
    (hk : ∀ v, C v = 0 ↔ P v = 0) (v : W) :
    shear P C (shear C P v) = v := by
  have hc : C (C v) = C v := congrArg (fun T : W →L[ℝ] W => T v) hC
  have hp : P (P v) = P v := congrArg (fun T : W →L[ℝ] W => T v) hP
  simp only [shear_apply,map_sub,map_add,hc,hp,common_kernel hP hk,
    common_kernel hC (fun v => (hk v).symm)]
  abel

lemma shear_fixed {C P : W →L[ℝ] W} (hC : C*C = C) (hP : P*P = P)
    (hk : ∀ v, C v = 0 ↔ P v = 0) (v : W) :
    C (shear C P v) = shear C P v ↔ P v = v := by
  have hc : C (C v) = C v := congrArg (fun T : W →L[ℝ] W => T v) hC
  simp only [shear_apply,map_sub,map_add,hc,common_kernel hP hk,add_sub_cancel_right]
  rw [eq_sub_iff_add_eq,add_comm,add_left_inj]

end Linear

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {U : ∀ x : M, Submodule ℝ (TangentSpace I x)} {p : M}

/-- A C¹ family of linear coordinate changes on a neighborhood of p. -/
structure Straightening (U : ∀ x : M, Submodule ℝ (TangentSpace I x)) (p : M) where
  O : Set M
  mem : p ∈ O
  isOpen : IsOpen O
  sub : O ⊆ domain I p
  A : M → (W →L[ℝ] W)
  B : M → (W →L[ℝ] W)
  smooth : ContMDiffOn I 𝓘(ℝ,W →L[ℝ] W) 1 A O
  invSmooth : ContMDiffOn I 𝓘(ℝ,W →L[ℝ] W) 1 B O
  left : ∀ x ∈ O, ∀ v, B x (A x v) = v
  right : ∀ x ∈ O, ∀ v, A x (B x v) = v
  center : ∀ v, A p v = v
  straighten : ∀ x ∈ O, ∀ v, write I p p (A x v) ∈ U p ↔ write I p x v ∈ U x

theorem straighten_of_projector [I.Boundaryless] {S : Submodule ℝ (TangentSpace I p)}
    {F : W → (W →L[ℝ] W)} (hF : ContDiffAt ℝ 1 F (extChartAt I p p))
    (h : ∀ᶠ y in 𝓝 p,
      let P := F (extChartAt I p y)
      P*P = P ∧ (∀ v, P v = v ↔ write I p y v ∈ U y) ∧
        (∀ v, P v = 0 ↔ write I p p v ∈ S)) :
    Nonempty (Straightening U p) := by
  let P := F ∘ extChartAt I p
  let C := P p
  have hs : ∀ᶠ x in 𝓝 p, ContMDiffAt I 𝓘(ℝ,W →L[ℝ] W) 1 P x := by
    have hc := (LocalAddition.chart_smooth (domain_iff.mp (mem_domain I p))).continuousAt
    filter_upwards [domain_nhds I p,hc.eventually (hF.eventually (by norm_num))] with x hx hf
    exact (contMDiffAt_iff_contDiffAt.mpr hf).comp _
      ((LocalAddition.chart_smooth (domain_iff.mp hx)).of_le (by simp))
  obtain ⟨O,ho,hopen,hp⟩ := eventually_nhds_iff.mp
    (h.and (hs.and (domain_nhds I p)))
  have h₁ : ContMDiffOn I 𝓘(ℝ,W →L[ℝ] W) 1 P O := fun x hx =>
    (ho x hx).2.1.contMDiffWithinAt
  have h₂ (x) (hx : x ∈ O) (v) : C v = 0 ↔ P x v = 0 :=
    ((ho p hp).1.2.2 v).trans ((ho x hx).1.2.2 v).symm
  have h₃ : C*C = C := (ho p hp).1.1
  refine ⟨⟨O,hp,hopen,fun x hx => (ho x hx).2.2,
    (fun x => shear C (P x)),(fun x => shear (P x) C),?_,?_,?_,?_,?_,?_⟩⟩
  · exact (contMDiffOn_const.add contMDiffOn_const).sub h₁
  · exact (contMDiffOn_const.add h₁).sub contMDiffOn_const
  · exact fun x hx => shear_inverse h₃ (ho x hx).1.1 (h₂ x hx)
  · exact fun x hx => shear_inverse (ho x hx).1.1 h₃ (fun v => (h₂ x hx v).symm)
  · intro v
    rw [shear_apply,show P p = C from rfl,add_sub_cancel_right]
  · intro x hx v
    exact ((ho p hp).1.2.1 _).symm.trans
      ((shear_fixed h₃ (ho x hx).1.1 (h₂ x hx) v).trans ((ho x hx).1.2.1 _))

end OneSided.UnstableRegular
