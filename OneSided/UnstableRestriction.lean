module

public import OneSided.DirectionRate

/-!
# Forward derivatives on the unstable bundle

At each time, the supremum of the condition numbers of the forward
restrictions equals the corresponding supremum for the inverse map on
its contracting bundle. In particular we do not have to assume either
continuity of the given splitting or boundedness of its condition numbers.
-/

@[expose] public section
open Manifold Bundle Function Set Filter Topology
namespace OneSided.AnosovSplitting

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [RiemannianBundle (fun x : M => TangentSpace I x)]
    {f : M ≃ₜ M} {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (A : AnosovSplitting I f S U)
    (hf : MDifferentiable I I f) (hi : MDifferentiable I I f.symm)

include A

theorem unstable_map_eq (n : ℕ) (x : M) :
    (U x).map (stableSpace.ambient hf hi n x).toLinearEquiv.toLinearMap = U (f^[n] x) := by
  let L := stableSpace.ambient hf hi n x
  ext y
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact maps_iterate hf A.unstable n x v hv
  · intro hy
    obtain ⟨w,hw⟩ := L.surjective y
    have hm : w ∈ S x ⊔ U x := by rw [(A.split x).sup_eq_top]; exact Submodule.mem_top
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hm
    rw [map_add] at hw
    have h : L u ∈ S (f^[n] x) ⊓ U (f^[n] x) := by
      refine ⟨maps_iterate hf A.stable n x u hu, ?_⟩
      rw [← hw] at hy
      exact ((U _).add_mem_iff_left (maps_iterate hf A.unstable n x v hv)).mp hy
    rw [(A.split _).inf_eq_bot, Submodule.mem_bot] at h
    exact ⟨v, hv, by rw [h, zero_add] at hw; exact hw⟩

noncomputable def unstableRestriction (n : ℕ) (x : M) :
    U x ≃L[ℝ] U (f^[n] x) :=
  (stableSpace.ambient hf hi n x).ofSubmodules _ _ (A.unstable_map_eq hf hi n x)

theorem unstableRestriction_apply (n : ℕ) (x : M) (u : U x) :
    (A.unstableRestriction hf hi n x u).val = mfderiv I I (f^[n]) x u.val := rfl

noncomputable def Ku (n : ℕ) : ℝ :=
  ⨆ x, FiberCocycle.condition (A.unstableRestriction hf hi n x)

def unstableEquation11 : Prop :=
  Tendsto (fun n : ℕ => Real.log (A.Ku hf hi n) / (n : ℝ)) atTop (𝓝 0)

variable [CompactSpace M] [Nonempty M] [IsManifold I 1 M]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    (hc : ContMDiff I I 1 f) (hd : ContMDiff I I 1 f.symm)

include hc hd

private theorem ks_inverse_bound (n : ℕ) {K : ℝ} (hK : 0 ≤ K) :
    stableSpace.Ks (f := f.symm) hi hf n ≤ K ↔ DirectionBound I f U n K := by
  rw [A.directionBound_reverse n K hf hi]
  erw [stableSpace.Ks_le_iff (f := f.symm) (hf := hi) (hi := hf) hd hc hK n]
  have he : U = stableSpace I f.symm := funext (A.unstable_eq hf hi)
  rw [he]
  rfl

theorem Ku_eq_inverse (n : ℕ) : A.Ku hf hi n = stableSpace.Ks (f := f.symm) hi hf n := by
  have hK := stableSpace.Ks_nonneg (f := f.symm) (hf := hi) (hi := hf) hd hc n
  have hb := (A.ks_inverse_bound hf hi hc hd n hK).mp le_rfl
  have hu (x : M) : FiberCocycle.condition (A.unstableRestriction hf hi n x) ≤
      stableSpace.Ks (f := f.symm) hi hf n :=
    (FiberCocycle.condition_le_iff_stretch _ hK).mpr fun u v ↦ hb x u u.property v v.property
  have hle (x : M) :
      FiberCocycle.condition (A.unstableRestriction hf hi n x) ≤ A.Ku hf hi n :=
    le_ciSup (show BddAbove (Set.range fun y ↦
      FiberCocycle.condition (A.unstableRestriction hf hi n y)) from
      ⟨_, forall_mem_range.mpr hu⟩) x
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  have hpos : 0 ≤ A.Ku hf hi n :=
    le_trans (by unfold FiberCocycle.condition; positivity) (hle x)
  refine le_antisymm (ciSup_le hu) ((A.ks_inverse_bound hf hi hc hd n hpos).mpr ?_)
  intro y u hu v hv
  exact (FiberCocycle.condition_le_iff_stretch _ hpos).mp (hle y) ⟨u,hu⟩ ⟨v,hv⟩

theorem unstableEquation11_iff :
    A.unstableEquation11 hf hi ↔ stableSpace.Equation11 (f := f.symm) hi hf := by
  simp only [unstableEquation11, stableSpace.Equation11, A.Ku_eq_inverse hf hi hc hd]

end OneSided.AnosovSplitting
