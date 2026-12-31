module

public import OneSided.ReverseSplitting
public import OneSided.StableStretch

/-!
# Same-orbit distortion in either invariant direction

These comparisons use only forward derivatives. On the unstable summand a
change of base point and interchange of the vectors gives the estimate for
the inverse with exactly the same constant and the same time.
-/

@[expose] public section

open Manifold Bundle Function Filter
namespace OneSided

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [RiemannianBundle (fun x : M => TangentSpace I x)]
    {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}

/-- The finite-time distortion bound on a specified subbundle. -/
def DirectionBound (I : ModelWithCorners ℝ W H)
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    (f : M ≃ₜ M) (E : ∀ x : M, Submodule ℝ (TangentSpace I x)) (n : ℕ) (K : ℝ) : Prop :=
  ∀ x, ∀ u ∈ E x, ∀ v ∈ E x,
    ‖mfderiv I I (f^[n]) x u‖ * ‖v‖ ≤ K * (‖u‖ * ‖mfderiv I I (f^[n]) x v‖)

def DirectionRate (I : ModelWithCorners ℝ W H)
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    (f : M ≃ₜ M) (E : ∀ x : M, Submodule ℝ (TangentSpace I x)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, DirectionBound I f E n (Real.exp (ε * n))

namespace AnosovSplitting

variable (A : AnosovSplitting I f S U)
    (hf : MDifferentiable I I f) (hi : MDifferentiable I I f.symm)

private theorem bound_inverse {n : ℕ} {K : ℝ}
    (hf : MDifferentiable I I f) (hi : MDifferentiable I I f.symm)
    (hm : ∀ x v, v ∈ U x → mfderiv I I f.symm x v ∈ U (f.symm x))
    (hb : DirectionBound I f U n K) : DirectionBound I f.symm U n K := by
  intro x u hu v hv
  let L := mfderiv I I (f.symm^[n]) x
  have hnorm (w : TangentSpace I x) :
      ‖mfderiv I I (f^[n]) (f.symm^[n] x) (L w)‖ = ‖w‖ := by
    have he : (f^[n]) ∘ (f.symm^[n]) = id :=
      funext ((show LeftInverse (⇑f) (⇑f.symm) from f.right_inv).iterate n)
    dsimp only [L]
    rw [← mfderiv_comp_apply x (BlockCharts.mdiff_iterate I hf n _)
      (BlockCharts.mdiff_iterate I hi n x)]
    exact (congrArg (fun g : M → M ↦ ‖mfderiv I I g x w‖) he).trans
      (by rw [mfderiv_id]; rfl)
  have h := hb (f.symm^[n] x) (L v) (maps_iterate hi hm n x v hv)
    (L u) (maps_iterate hi hm n x u hu)
  rw [hnorm, hnorm, mul_comm ‖v‖, mul_comm ‖L v‖] at h
  exact h

include A

theorem directionBound_reverse (n : ℕ) (K : ℝ)
    (hf : MDifferentiable I I f) (hi : MDifferentiable I I f.symm) :
    DirectionBound I f U n K ↔ DirectionBound I f.symm U n K :=
  ⟨bound_inverse hf hi (A.reverse hf hi).stable,
    bound_inverse (f := f.symm) hi hf A.unstable⟩

theorem directionRate_stable : DirectionRate I f S ↔ StableRate I f := by
  have hs : S = stableSpace I f := funext A.stable_eq
  rw [hs]
  rfl

theorem directionRate_unstable (hf : MDifferentiable I I f)
    (hi : MDifferentiable I I f.symm) : DirectionRate I f U ↔ StableRate I f.symm := by
  rw [← (A.reverse hf hi).directionRate_stable]
  unfold DirectionRate
  exact forall_congr' fun _ ↦ forall_congr' fun _ ↦
    eventually_congr (.of_forall fun n ↦ A.directionBound_reverse n _ hf hi)

variable [CompactSpace M] [Nonempty M] [IsManifold I 1 M]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    (hc : ContMDiff I I 1 f) (hd : ContMDiff I I 1 f.symm)

theorem forward_unstable_iff (hc : ContMDiff I I 1 f) (hd : ContMDiff I I 1 f.symm) :
    DirectionRate I f U ↔ stableSpace.Equation11 (f := f.symm)
      (hd.mdifferentiable (by norm_num)) (hc.mdifferentiable (by norm_num)) :=
  (A.directionRate_unstable (hc.mdifferentiable (by norm_num)) (hd.mdifferentiable (by norm_num))).trans
    (stableSpace.equation11_iff_stretch hd hc).symm

end AnosovSplitting
end OneSided
