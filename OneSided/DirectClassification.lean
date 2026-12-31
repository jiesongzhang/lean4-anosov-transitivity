module

public import OneSided.TheoremA
public import OneSided.DynamicRealization
public import OneSided.VectorModelGroup

/-!
# Classification by matching a lattice first

This proof does not use torsion conjugacy class counting or the
construction of an affine action by averaging. It additionally exhibits
a finite-index abelian subgroup of the original fundamental group.
-/

@[expose] public section
open Manifold Filter Function Bundle Topology Set

namespace OneSided.CenteredFamily
variable {W H M T E V : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [MetricSpace M] [ChartedSpace H M] [MetricSpace T]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : M ≃ₜ M} (C : CenteredFamily M T E V)
    {log : ∀ x : M, M → TangentSpace I x}
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [CompactSpace T]
    [RiemannianBundle (fun x : M => TangentSpace I x)] [IsManifold I 1 M]
    [IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)]
    [IsRiemannianManifold I M]
    (h : C.Smooth I) (hj : C.JointParam I) (hl : C.CommonLog I log)
    [CompactSpace M] [ConnectedSpace M] [FiniteDimensional ℝ W]
    {S U : ∀ x : M, Submodule ℝ (TangentSpace I x)}
    (A : AnosovSplitting I f S U) (ha : C.Adapted I S U)
    (frames : AnosovSplitting.HolderFrames S U E V)
    (smoothLog : AnosovSplitting.SmoothLog I log)
    (hd : C.RegularRow I log f)
    (hf : ContMDiff I I 1 f) (hi : ContMDiff I I 1 f.symm)

include h hj hl A ha frames smoothLog hd hf hi

variable [Nontrivial M]

open ProductCover

theorem direct_classification (x : M) (growth : GrowthTheorem) (completion : CompletionTheorem)
    (rate : stableSpace.Equation11 (hf.mdifferentiable one_ne_zero)
      (hi.mdifferentiable one_ne_zero)) :
    (∃ A : Subgroup (FundamentalGroup M x), A.FiniteIndex ∧ IsMulCommutative A) ∧
    Mixing f ∧ HasTorusModel f := by
  have hp := A.projectedLog_of_holder (A.holderProjection_of_frames frames) smoothLog
  have Q := C.quantitativePower h hj hl A ha hp hd hf hi rate
  have hb : SimplyConnectedBasis M := basis_of_model I
  obtain ⟨X,_,p,ho,hc,hsc,hlc,hpr,_,his,⟨net⟩,⟨F,hF⟩,props⟩ := Q.shadow_cover hb x
  let φ := fundamental_deck hc ho x
  obtain ⟨d,hg⟩ := Q.growth hb
  have gr : PolynomialGrowth (deck p) d := (hg x).transfer φ
  have : Group.FG (deck p) := gr.1
  obtain ⟨N,hn,hfi,hfg,hnil⟩ := MalcevLattice.characteristic_of_virtual (growth _ _ gr)
  obtain ⟨Y,gy,ty,topY,nilY,m,J,i,fin,disc,co⟩ := completion N
  have inj := Q.finite_kernel hb hc hF (deckAut_apply hF) i fin J
  obtain ⟨D,-⟩ := MalcevLattice.of_uniform J i inj disc co
  obtain ⟨prod,_,sh⟩ := props F hF
  obtain ⟨B,-⟩ := MalcevLattice.dynamic_realization hc ho hF (deckAut hF)
    (MalcevLattice.characteristic_mem N _) (deckAut_apply hF) D J net prod sh
  obtain ⟨mix,ab,r,hr,hr',model⟩ :=
    C.classification_of_nilpotent h hj hl A ha hp hd hf hi B J rate
  let P := N.comap φ.toMonoidHom
  refine ⟨⟨P,inferInstance,?_⟩,mix,Module.finrank ℝ (RealCoords m),
    deck p ⧸ B.N,inferInstance,r,hr,hr',model⟩
  have comm (a b : N) : a*b = b*a := by
    apply inj
    rw [map_mul,map_mul]
    exact ab _ _
  apply IsMulCommutative.of_comm
  intro a b
  apply Subtype.ext
  apply φ.injective
  rw [Subgroup.coe_mul,Subgroup.coe_mul,map_mul,map_mul]
  exact congrArg Subtype.val (comm ⟨_,a.property⟩ ⟨_,b.property⟩)

end OneSided.CenteredFamily
