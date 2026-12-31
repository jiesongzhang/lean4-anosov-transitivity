module

public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

/-!
# Uniform comparison of continuous Riemannian norms

The underlying tangent vector and its chart coordinates are independent
of the Riemannian structure. We express both norms as explicit functions,
so neither is silently chosen by typeclass inference in the comparison.
-/

@[expose] public section
noncomputable section
open Manifold Bundle Filter Topology Set
namespace OneSided.BundleMetric

variable {W H M : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [TopologicalSpace H] {I : ModelWithCorners ℝ W H}
    [TopologicalSpace M] [ChartedSpace H M]

abbrev Metric (I : ModelWithCorners ℝ W H) (M : Type) [TopologicalSpace M] [ChartedSpace H M] :=
  RiemannianBundle (fun x : M => TangentSpace I x)

def len (R : Metric I M) (x : M) (v : TangentSpace I x) : ℝ :=
  let _ : Metric I M := R
  ‖v‖

theorem len_nonneg (R : Metric I M) (x : M) (v : TangentSpace I x) :
    0 ≤ len R x v := by
  let _ : Metric I M := R
  exact norm_nonneg v

variable [IsManifold I 1 M]

def ContinuousMetric (R : Metric I M) : Prop :=
  let _ : Metric I M := R
  IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x)

def coordinate (I : ModelWithCorners ℝ W H) [IsManifold I 1 M] (p x : M)
    (v : TangentSpace I x) : W :=
  (trivializationAt W (TangentSpace I) p).continuousLinearMapAt ℝ x v

set_option backward.isDefEq.respectTransparency false in
theorem coord_bounds (R : Metric I M) (hR : ContinuousMetric R) (p : M) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ x in 𝓝 p, ∀ v : TangentSpace I x,
      ‖coordinate I p x v‖ ≤ K * len R x v ∧ len R x v ≤ K * ‖coordinate I p x v‖ := by
  let _ : Metric I M := R
  let _ : IsContinuousRiemannianBundle W (fun x : M => TangentSpace I x) := hR
  let T := trivializationAt W (TangentSpace I) p
  obtain ⟨A,_,hA⟩ := eventually_norm_trivializationAt_lt W (TangentSpace I) p
  obtain ⟨B,_,hB⟩ := eventually_norm_symmL_trivializationAt_lt W (TangentSpace I) p
  let K := max 1 (max A B)
  have ha : A ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hb : B ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K,le_max_left _ _,?_⟩
  have hp : p ∈ T.baseSet := FiberBundle.mem_baseSet_trivializationAt' p
  filter_upwards [hA,hB,T.open_baseSet.mem_nhds hp] with x hx hy hz v
  change ‖T.continuousLinearMapAt ℝ x v‖ ≤ K * ‖v‖ ∧
    ‖v‖ ≤ K * ‖T.continuousLinearMapAt ℝ x v‖
  refine ⟨((T.continuousLinearMapAt ℝ x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (hx.le.trans ha) (norm_nonneg _)),?_⟩
  conv_lhs => rw [← T.symmL_continuousLinearMapAt (R := ℝ) hz v]
  exact ((T.symmL ℝ x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hy.le.trans hb) (norm_nonneg _))

def Dominates (R R' : Metric I M) (K : ℝ) : Prop :=
  ∀ x v, len R' x v ≤ K * len R x v

theorem dominates [CompactSpace M] {R R' : Metric I M}
    (hR : ContinuousMetric R) (hR' : ContinuousMetric R') :
    ∃ K : ℝ, 1 ≤ K ∧ Dominates R R' K := by
  let P (K : ℝ) := interior {x | ∀ v, len R' x v ≤ K * len R x v}
  have hm : Monotone P := fun _ _ h => interior_mono fun x hx v =>
    (hx v).trans (mul_le_mul_of_nonneg_right h (len_nonneg R x v))
  have hc : univ ⊆ ⋃ K, P K := by
    intro p _
    obtain ⟨A,hA,ha⟩ := coord_bounds R hR p
    obtain ⟨B,hB,hb⟩ := coord_bounds R' hR' p
    refine mem_iUnion.mpr ⟨B*A,mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [ha,hb] with x hx hy v
    rw [mul_assoc]
    exact (hy v).2.trans (mul_le_mul_of_nonneg_left (hx v).1 (zero_le_one.trans hB))
  obtain ⟨K,hK⟩ := isCompact_univ.elim_directed_cover P (fun _ => isOpen_interior)
    hc hm.directed_le
  exact ⟨max 1 K,le_max_left _ _,fun x => interior_subset
    (hm (le_max_right _ _) (hK (mem_univ x)))⟩

structure Comparable (R R' : Metric I M) (K : ℝ) : Prop where
  one_le : 1 ≤ K
  upper : Dominates R R' K
  lower : Dominates R' R K

theorem comparable [CompactSpace M] {R R' : Metric I M}
    (hR : ContinuousMetric R) (hR' : ContinuousMetric R') :
    ∃ K : ℝ, Comparable R R' K := by
  obtain ⟨A,hA,ha⟩ := dominates hR hR'
  obtain ⟨B,_,hb⟩ := dominates hR' hR
  exact ⟨max A B,hA.trans (le_max_left _ _),
    fun x v => (ha x v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (len_nonneg _ _ _)),
    fun x v => (hb x v).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (len_nonneg _ _ _))⟩

end OneSided.BundleMetric

