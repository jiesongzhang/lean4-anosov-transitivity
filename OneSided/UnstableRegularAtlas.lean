module

public import OneSided.UnstableRegularCoordinateStep
public import OneSided.UnstableRegularGraph

/-!
# Differentiability of the unstable graphs on all compact coordinate patches
-/

@[expose] public section
noncomputable section
open Manifold Bundle Function Filter Set Topology
open scoped ContDiff
namespace OneSided.UnstableRegular

open BundleHolder

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H} [I.Boundaryless]
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [FiniteDimensional ℝ W] [RiemannianBundle (fun x : M => TangentSpace I x)]
    {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    {p a y : M} {u : W} {n : ℕ}

variable {A : AnosovSplitting I f S U} {hf : ContMDiff I I 2 f} {hi : ContMDiff I I 2 f.symm}

namespace System
variable (K : System A.split p)

omit [I.Boundaryless] in
lemma bounds (ha : a ∈ K.s) (hy : y ∈ domain I a) (hu : extChartAt I a y ∈ K.K a) :
    ‖read I a y‖ ≤ K.L ∧ ‖write I a y‖ ≤ K.L := by
  obtain ⟨z,hz,he,h₁,h₂,_⟩ := K.valid _ ha _ hu
  have hh : z = y := by
    rw [← (extChartAt I a).left_inv (domain_iff.mp hz),he,
      (extChartAt I a).left_inv (domain_iff.mp hy)]
  subst z
  exact ⟨h₁,h₂⟩

omit [I.Boundaryless] in
lemma regular (ha : a ∈ K.s) (hu : u ∈ K.K a) :
    ContinuousAt (Q A.split a) u ∧ Q A.split a u * Q A.split a u = Q A.split a u := by
  obtain ⟨y,hy,rfl,_,_,hc⟩ := K.valid _ ha _ hu
  exact ⟨hc,by rw [Q_at _ hy]; exact coord_idempotent _ _ _ (write_read hy)⟩

theorem atlas (H : Bunched (hf.of_le one_le_two) (hi.of_le one_le_two) A K.L n) :
    Atlas (fun i : K.s => K.K i.val) (fun i : K.s => off (Q A.split i.val)) := by
  refine ⟨fun i => K.compact i.val,?_,?_⟩
  · intro i t ht
    have h₁ := (K.regular (A := A) i.property ht.1).1
    have h₂ := (K.regular (A := A) i.property ht.2).1
    exact ((continuousAt_const.sub h₂).comp (f := Prod.snd) (x := t) continuousAt_snd).mul
      (h₁.comp (f := Prod.fst) (x := t) continuousAt_fst)
  · intro i u hu
    obtain ⟨y,hy,rfl,h₃,h₄,hq⟩ := K.valid _ i.property _ hu
    obtain ⟨b,hb,hx,hv⟩ := K.cover ((power f n).symm y)
    obtain ⟨h₁,h₂⟩ := K.bounds (A := A) hb hx (interior_subset hv)
    obtain ⟨R,hR⟩ := coordinate_step A hf hi H hy hx hq h₁ h₂ h₃ h₄
    exact ⟨⟨b,hb⟩,R,by rw [hR]; exact hv⟩

theorem graph (H : Bunched (hf.of_le one_le_two) (hi.of_le one_le_two) A K.L n) :
    let q := Q A.split p
    let u := extChartAt I p p
    ∃ F : W → (W →L[ℝ] W), ContDiffAt ℝ 1 F u ∧ ∀ᶠ v in 𝓝 u, Graph (q u) (q v) (F v) := by
  let _ := FiniteDimensional.completeSpace ℝ W
  have h := K.atlas (A := A) (hf := hf) (hi := hi) H
  have ht := isOpen_interior.eventually_mem K.central
  exact normalize_smooth (ht.mono fun _ hv => (K.regular (A := A) K.member (interior_subset hv)).1)
    (ht.mono fun _ hv => (K.regular (A := A) K.member (interior_subset hv)).2)
    (ht.mono fun _ hv => h.differentiable ⟨p,K.member⟩ hv)

end System
end OneSided.UnstableRegular
