module

public import OneSided.LocalAdditionFamily
public import OneSided.CenteredLog

/-!
# From local additions to a centered family

The chosen charts agree on their common logarithm regardless of the
reference chart or choice of local inverse. The intrinsic derivative
of each chart is the assigned frame.
-/

@[expose] public section
noncomputable section
open Bundle
open Manifold Function Filter Set Topology
open scoped ContDiff
namespace OneSided.LocalAddition

namespace Family.Valid
variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H} [I.Boundaryless]
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {L : ∀ x : M, M → TangentSpace I x}
    {T : Type} [MetricSpace T]
    {A : Family M W (E × V) T}

def centered (h : A.Valid I L) : CenteredFamily M T E V where
  «π» := A.projBase
  proj := A.proj
  onto := A.onto
  φ := fun p => (A.d p).φ I (A.projBase p)
  center := fun p => (h.good p).center
  cont := by
    intro p
    let R := Prod.map A.projBase (id : E × V → E × V)
    have hc := (h.good p).continuous.comp (f := R) (x := (p,0))
      (A.proj.prodMap continuous_id).continuousAt
    refine hc.congr ?_
    filter_upwards [(continuous_fst.tendsto (p,(0 : E × V))).eventually (A.fixed p)] with t ht
    change (A.d p).φ I (A.projBase t.1) t.2 = (A.d t.1).φ I (A.projBase t.1) t.2
    rw [ht]

theorem smooth (h : A.Valid I L) : h.centered.Smooth I := by
  intro p
  filter_upwards [(continuous_fst.tendsto (p,(0 : E × V))).eventually (A.fixed p),
    ((A.proj.prodMap continuous_id).tendsto (p,(0 : E × V))).eventually
      ((h.good p).diffeo h.regular)] with t ht hv
  change IsLocalDiffeomorphAt 𝓘(ℝ,E × V) I 1 ((A.d t.1).φ I (A.projBase t.1)) t.2
  rw [ht]
  exact hv

theorem frame (h : A.Valid I L) (p : T) (z : E × V) :
    h.centered.frame I p z = (A.d p).basis I (A.projBase p) z :=
  (h.good p).derivative h.regular z

theorem common (h : A.Valid I L) : h.centered.CommonLog I L := by
  intro p
  filter_upwards [(continuous_fst.tendsto (p,(0 : E × V))).eventually (A.fixed p),
    ((A.proj.prodMap continuous_id).tendsto (p,(0 : E × V))).eventually
      (h.good p).forward] with t ht hv
  rw [h.frame]
  change L (A.projBase t.1) ((A.d t.1).φ I (A.projBase t.1) t.2) = _
  rw [ht]
  exact hv.2.2.2

theorem adapted [RiemannianBundle (fun x : M => TangentSpace I x)]
    {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (h : A.Valid I L) (ha : ∀ p, (A.d p).Aligned I S U (A.projBase p)) :
    h.centered.Adapted I S U where
  horizontal p z := by rw [h.frame]; exact (ha p).horizontal z
  vertical p z := by rw [h.frame]; exact (ha p).vertical z
  normS p u := by rw [h.frame]; exact (ha p).normS u
  normU p v := by rw [h.frame]; exact (ha p).normU v

theorem coord_eq (h : A.Valid I L) (p : T) {w : M}
    (hw : w ∈ (extChartAt I (A.d p).a).source) :
    h.centered.coord I L p w = (A.d p).ψ I L (A.projBase p) w := by
  apply (h.centered.bijective h.smooth p).injective
  rw [h.centered.coord_spec h.smooth,h.frame,(h.good p).basis_ψ hw]
  rfl

theorem joint (h : A.Valid I L) : h.centered.JointParam I := by
  intro p
  have hp := (h.good p).chart_parametric (mem_extChartAt_source _)
  refine (hp.pullback («π» := A.projBase) (q := p)
    (g := fun t => extChartAt I (A.projBase p) ∘ h.centered.φ t)
    A.proj.continuousAt ?_).joint
  filter_upwards [(continuous_fst.tendsto (p,(0 : E × V))).eventually (A.fixed p)] with t ht
  change extChartAt I (A.projBase p) ((A.d t.1).φ I (A.projBase t.1) t.2) =
    extChartAt I (A.projBase p) ((A.d p).φ I (A.projBase t.1) t.2)
  rw [ht]

end Family.Valid
end OneSided.LocalAddition
