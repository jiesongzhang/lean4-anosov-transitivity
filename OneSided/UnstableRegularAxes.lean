module

public import OneSided.UnstableRegularStraighten

/-!
# Transporting the whole tangent space and its unstable subspace
-/

@[expose] public section
noncomputable section
open Manifold Bundle Function Filter Set Topology
open scoped ContDiff
namespace OneSided.UnstableRegular

open BundleHolder
namespace Straightening
variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {U : ∀ x : M, Submodule ℝ (TangentSpace I x)} {p : M}
    (L : Straightening U p)

def outward (x : M) : TangentSpace I p →L[ℝ] TangentSpace I x :=
  (write I p x).comp ((L.B x).comp (read I p p))

def inward (x : M) : TangentSpace I x →L[ℝ] TangentSpace I p :=
  (write I p p).comp ((L.A x).comp (read I p x))

def axes (x : M) (hx : x ∈ L.O) : TangentSpace I p ≃L[ℝ] TangentSpace I x :=
  ContinuousLinearEquiv.equivOfInverse (L.outward x) (L.inward x) (by
    intro v
    simp only [inward,outward,ContinuousLinearMap.comp_apply,read_write (L.sub hx),
      L.right x hx,write_read (mem_domain I p)]) (by
    intro v
    simp only [inward,outward,ContinuousLinearMap.comp_apply,read_write (mem_domain I p),
      L.left x hx,write_read (L.sub hx)])

lemma axis_iff (x : M) (hx : x ∈ L.O) (v : TangentSpace I p) :
    L.axes x hx v ∈ U x ↔ v ∈ U p := by
  change write I p x (L.B x (read I p p v)) ∈ U x ↔ _
  rw [← L.straighten x hx,L.right x hx,write_read (mem_domain I p)]

lemma axis_range (x : M) (hx : x ∈ L.O) :
    (U p).map (L.axes x hx).toLinearEquiv.toLinearMap = U x := by
  ext v
  obtain ⟨w,rfl⟩ := (L.axes x hx).surjective v
  exact ⟨fun ⟨u,hu,he⟩ => (L.axis_iff x hx w).mpr ((L.axes x hx).injective he ▸ hu),
    fun h => ⟨w,(L.axis_iff x hx w).mp h,rfl⟩⟩

def param (x : M) : U p →L[ℝ] TangentSpace I x :=
  (L.outward x).comp (U p).subtypeL

lemma param_center (v : U p) : L.param p v = (v : TangentSpace I p) := by
  have h (u : W) : L.B p u = u := by simpa only [L.center] using L.left p L.mem u
  change write I p p (L.B p (read I p p v)) = _
  rw [h,write_read (mem_domain I p)]

lemma param_isEquiv (x : M) (hx : x ∈ L.O) :
    ∃ e : U p ≃L[ℝ] U x, ∀ v : U p, L.param x v = (e v : TangentSpace I x) :=
  ⟨(L.axes x hx).ofSubmodules _ _ (L.axis_range x hx),fun _ => rfl⟩

end Straightening
end OneSided.UnstableRegular
