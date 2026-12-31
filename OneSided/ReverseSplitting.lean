module

public import OneSided.AnosovSplitting

/-!
# Reversing time in the tangent splitting

Forward invariance of both complementary spaces and invertibility of
the tangent map imply backward invariance. The exponential estimates
then reverse with exactly the same two constants.
-/

@[expose] public section
open Manifold Function Filter Topology Set Bundle
namespace OneSided.AnosovSplitting
variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [RiemannianBundle (fun x : M => TangentSpace I x)]
    {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}

private theorem reflect {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {P Q : Submodule ℝ X} {R T : Submodule ℝ Y}
    (h : IsCompl P Q) (k : IsCompl R T) (L : X →L[ℝ] Y) (hi : Injective L)
    (hp : ∀ v ∈ P, L v ∈ R) (hq : ∀ v ∈ Q, L v ∈ T)
    (w : X) (hw : L w ∈ R) : w ∈ P := by
  have hm : w ∈ P ⊔ Q := by rw [h.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hm
  rw [map_add] at hw
  have h₀ : L v ∈ R ⊓ T := ⟨(R.add_mem_iff_right (hp u hu)).mp hw,hq v hv⟩
  rw [k.inf_eq_bot,Submodule.mem_bot] at h₀
  rwa [hi (h₀.trans (map_zero L).symm),add_zero]

variable (A : AnosovSplitting I f S U)
    (hf : MDifferentiable I I f) (hi : MDifferentiable I I f.symm)

include hf hi

omit [RiemannianBundle (fun x : M => TangentSpace I x)] in
private theorem forward_after_inverse (n : ℕ) (x : M) (v : TangentSpace I x) :
    tangentSpaceCast I (f^[n] (f.symm^[n] x)) x
      (mfderiv I I (f^[n]) (f.symm^[n] x) (mfderiv I I (f.symm^[n]) x v)) = v := by
  have he : (f^[n]) ∘ (f.symm^[n]) = id :=
    funext ((show LeftInverse (⇑f) (⇑f.symm) from f.right_inv).iterate n)
  have hu := mfderiv_comp_apply x (BlockCharts.mdiff_iterate I hf n (f.symm^[n] x))
    (BlockCharts.mdiff_iterate I hi n x) v
  have hv := congrArg (tangentSpaceCast I ((f^[n] ∘ f.symm^[n]) x) x) hu
  refine hv.symm.trans ?_
  rw [he,mfderiv_id]
  rfl

omit [RiemannianBundle (fun x : M => TangentSpace I x)] hf hi in
private theorem transport {x y : M} (h : y = x) {v : TangentSpace I y}
    {w : TangentSpace I x} (he : tangentSpaceCast I y x v = w) :
    (∀ P : ∀ z : M, Submodule ℝ (TangentSpace I z), w ∈ P x → v ∈ P y) := by
  subst x
  subst w
  exact fun _ hm => hm

omit hf hi in
private theorem equal_norm {x y : M} (h : y = x) {v : TangentSpace I y}
    {w : TangentSpace I x} (he : tangentSpaceCast I y x v = w) : ‖v‖ = ‖w‖ := by
  subst x
  subst w
  rfl

include A

theorem reverse : AnosovSplitting I f.symm U S := by
  have ht (x : M) (v : TangentSpace I x) := transport (f.apply_symm_apply x)
    (forward_after_inverse hf hi 1 x v)
  have hU (x : M) (v : TangentSpace I x) (hv : v ∈ U x) :
      mfderiv I I f.symm x v ∈ U (f.symm x) :=
    reflect (A.split _).symm (A.split _).symm (mfderiv I I f (f.symm x))
      (stableSpace.ambient hf hi 1 _).injective (A.unstable _) (A.stable _) _ (ht x v U hv)
  have hS (x : M) (v : TangentSpace I x) (hv : v ∈ S x) :
      mfderiv I I f.symm x v ∈ S (f.symm x) :=
    reflect (A.split _) (A.split _) (mfderiv I I f (f.symm x))
      (stableSpace.ambient hf hi 1 _).injective (A.stable _) (A.unstable _) _ (ht x v S hv)
  obtain ⟨C,q,hC,hq,hq',h⟩ := A.bounds
  refine ⟨fun x => (A.split x).symm,hU,hS,C,q,hC,hq,hq',fun n x => ?_⟩
  have hn (v : TangentSpace I x) := equal_norm
    ((show LeftInverse (⇑f) (⇑f.symm) from f.right_inv).iterate n x)
      (forward_after_inverse hf hi n x v)
  constructor
  · intro v hv
    have he := (h n _).2 _ (maps_iterate hi hU n x v hv)
    rwa [hn v] at he
  · intro v hv
    have he := (h n _).1 _ (maps_iterate hi hS n x v hv)
    rwa [hn v] at he

theorem unstable_eq (x : M) : U x = stableSpace I f.symm x :=
  (A.reverse hf hi).stable_eq x

end OneSided.AnosovSplitting
