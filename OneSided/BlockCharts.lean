module

public import OneSided.CrossPerturbation
public import OneSided.UniformBlocks
public import OneSided.CrossDisks
public import OneSided.CrossShadowing
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Local derivative data for the two path atlases

The model chart and the two diagonal blocks may vary discontinuously
with the centers. Only the norm of the derivative error must tend to zero
as a pair approaches an exact step and the coordinate approaches zero.
Compactness, the mean value inequality and the cross equations construct
a common box, the two families of arcs and the local intersections.
-/

@[expose] public section

open Set Metric Filter Topology unitInterval
open scoped NNReal
namespace OneSided

variable {M S U : Type} [MetricSpace M] [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {g : M ≃ₜ M}

/-- Affine interpolation supplies the segment hypothesis on either disk. -/
theorem segments_closedBall (x : S) (R : ℝ) : HasSegments (closedBall x R) := by
  intro p q
  let c (t : I) : closedBall x R := ⟨AffineMap.lineMap p.val q.val (t : ℝ),
    (convex_closedBall x R).lineMap_mem p.property q.property t.property⟩
  refine ⟨c, (AffineMap.lineMap_continuous.comp continuous_subtype_val).subtype_mk _,
    Subtype.ext (by simp [c]), Subtype.ext (by simp [c]), ?_⟩
  intro s t hst
  change dist (AffineMap.lineMap p.val q.val (s : ℝ)) (AffineMap.lineMap p.val q.val (t : ℝ))
    ≤ dist p.val q.val * _
  rw [dist_lineMap_lineMap, Real.dist_eq, abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr (show s.val ≤ t.val from hst)), mul_comm]

/-- Quantitative hypotheses on one-step coordinate maps. Only the germs
at the orbit graph matter. The two block bounds are ordinary hyperbolicity
bounds, without a condition-number or spectral hypothesis on either block. -/
structure BlockCharts (g : M ≃ₜ M) (S U : Type)
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup U] [NormedSpace ℝ U] where
  φ : M → S × U → M
  center : ∀ x, φ x 0 = x
  A : ℝ
  B : ℝ
  posA : 0 < A
  posB : 0 < B
  ρ : ℝ
  pos : 0 < ρ
  lift : ∀ x y, dist x y < ρ → ∃ z, φ x z = y ∧ ‖z‖ ≤ B * dist x y
  ψ : M → M → S × U → S × U
  D : M → M → S × U → S × U →L[ℝ] S × U
  P : M → M → S ≃L[ℝ] S
  Q : M → M → U ≃L[ℝ] U
  a : ℝ≥0
  b : ℝ≥0
  tolerance : 0 < b
  lt : a + b < 1
  deriv : ∀ x, ∀ᶠ t : M × M × S × U in 𝓝 (x,g x,0),
    HasFDerivAt (ψ t.1 t.2.1) (D t.1 t.2.1 t.2.2) t.2.2
  error : ∀ x, Tendsto (fun t : M × M × S × U =>
    ‖D t.1 t.2.1 t.2.2 - (P t.1 t.2.1).toContinuousLinearMap.prodMap
        (Q t.1 t.2.1).toContinuousLinearMap‖) (𝓝 (x,g x,0)) (𝓝 0)
  germ : ∀ x, ∀ᶠ t : M × M × (S × U) × (S × U) in 𝓝 (x,g x,0,0),
    let (u,v,z,w) := t
    ‖(P u v).toContinuousLinearMap‖ ≤ a ∧ ‖(Q u v).symm.toContinuousLinearMap‖ ≤ a ∧
    dist (φ u z) (φ u w) ≤ A * dist z w ∧
    (g (φ u z) = φ v w ↔ ψ u v z = w)

namespace BlockCharts

variable (B : BlockCharts g S U)

/-- The exact horizontal block is the derivative on the stable direction
in the moving coordinates. -/
def stable (x : M) : S ≃L[ℝ] S := B.P x (g x)

theorem derivative_at_center (x : M) :
    HasFDerivAt (B.ψ x (g x)) ((B.stable x).toContinuousLinearMap.prodMap
      (B.Q x (g x)).toContinuousLinearMap) 0 := by
  have h : B.D x (g x) 0 = (B.stable x).toContinuousLinearMap.prodMap
      (B.Q x (g x)).toContinuousLinearMap :=
    sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique
      ((B.error x).comp (tendsto_const_nhds (x := (x,g x,(0 : S × U)))
        (f := (𝓝 (0 : ℝ))))) tendsto_const_nhds).symm)
  rw [← h]
  exact (B.deriv x).self_of_nhds

/-- The quantitative loss needed to apply the three-time criterion in
the original ambient metric. A separate metric criterion can replace it. -/
def Gap : Prop := B.A * ((B.a+B.b : ℝ≥0) : ℝ) * B.B < 1

variable [CompactSpace M] [FiniteDimensional ℝ S] [FiniteDimensional ℝ U]

/-- A uniform cross map on a closed box, obtained without a cutoff
extension. Shrinking the allowed jump controls the constant term. -/
theorem boxes_spec : ∃ (R : ℝ) (hR : 0 < R), ∃ C : CrossCharts g (closedBall (0 : S) R)
    (closedBall (0 : U) R), C.o = boxOrigin S U hR ∧
      (∀ x z, C.φ x z = B.φ x (z.1.val,z.2.val)) ∧ C.A = B.A ∧ C.B = B.B ∧ C.q = B.a + B.b := by
  let T (x y : M) := (B.P x y).toContinuousLinearMap.prodMap (B.Q x y).toContinuousLinearMap
  let H (x y : M) (z w : S × U) :=
    ‖(B.P x y).toContinuousLinearMap‖ ≤ B.a ∧ ‖(B.Q x y).symm.toContinuousLinearMap‖ ≤ B.a ∧
    dist (B.φ x z) (B.φ x w) ≤ B.A * dist z w ∧
    (g (B.φ x z) = B.φ y w ↔ B.ψ x y z = w)
  obtain ⟨R,hR,h⟩ := uniform_derivative_blocks (g := g) (T := T) (P := H)
    B.tolerance B.deriv B.error B.germ
  let q := B.a + B.b
  have hq : (q : ℝ) < 1 := NNReal.coe_lt_one.mpr B.lt
  let r := min (min R B.ρ) ((1 - (q : ℝ)) * R / B.B)
  have hr : 0 < r := lt_min (lt_min hR B.pos)
    (div_pos (mul_pos (sub_pos.mpr hq) hR) B.posB)
  have lift (x y : M) (hxy : dist x y < r) :
      ∃ z, B.φ x z = y ∧ ‖z‖ ≤ B.B * dist x y ∧ ‖z‖ ≤ (1 - (q : ℝ)) * R := by
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hxy
    obtain ⟨z,hz,hb⟩ := B.lift _ _ (lt_min_iff.mp h₁).2
    exact ⟨z,hz,hb,hb.trans ((mul_comm _ _).trans_le ((lt_div_iff₀ B.posB).mp h₂).le)⟩
  let ι (z : ClosedBox S U R) := (z.1.val,z.2.val)
  have mem (z : ClosedBox S U R) : ι z ∈ closedBall (0 : S × U) R :=
    mem_closedBall.mpr (max_le (mem_closedBall.mp z.1.property) (mem_closedBall.mp z.2.property))
  have small {z : S × U} (hz : ‖z‖ ≤ (1 - (q : ℝ)) * R) : z ∈ closedBall 0 R := by
    rw [mem_closedBall, dist_zero_right]
    exact hz.trans (mul_le_of_le_one_left hR.le (sub_le_self _ q.coe_nonneg))
  let C : CrossCharts g (closedBall (0 : S) R) (closedBall (0 : U) R) := {
    o := boxOrigin S U hR
    φ := fun x z => B.φ x (ι z)
    center := B.center
    A := B.A
    B := B.B
    posA := B.posA
    posB := B.posB
    ρ := r
    pos := hr
    chart := by
      intro x z w
      exact ((h x (g x) (by rwa [dist_self])).2.2 _ (mem z) _ (mem w)).2.2.1
    lift := by
      intro x y hxy
      obtain ⟨z,hz,hb,hz'⟩ := lift x y hxy
      obtain ⟨h₁,h₂⟩ := max_le_iff.mp (mem_closedBall.mp (small hz'))
      refine ⟨(⟨z.1,h₁⟩,⟨z.2,h₂⟩),hz,?_⟩
      change dist 0 z ≤ B.B * dist x y
      rwa [dist_zero_left]
    q := q
    lt := B.lt
    step := by
      intro x y hxy
      obtain ⟨hd,hb,hP⟩ := h x y (lt_min_iff.mp (lt_min_iff.mp hxy).1).1
      have ho : (0 : S × U) ∈ closedBall 0 R := mem_closedBall_self hR.le
      obtain ⟨w,hw,_,hw'⟩ := lift y (g x) ((dist_comm _ _).trans_lt hxy)
      have e := (hP 0 ho w (small hw')).2.2.2.mp (by rw [B.center,hw])
      have hh := hP 0 ho 0 ho
      exact cross_step_of_derivative (fun z w : ClosedBox S U R =>
        g (B.φ x (ι z)) = B.φ y (ι w)) hR (L := B.Q x y) hh.1 hh.2.1 B.lt
        ((congrArg norm e).trans_le hw' : ‖B.ψ x y 0‖ ≤ (1 - (q : ℝ)) * R)
        hd hb (fun z w => (hP _ (mem z) _ (mem w)).2.2.2) }
  exact ⟨R,hR,C,rfl,fun _ _ => rfl,rfl,rfl,rfl⟩

/-- The estimates alone suffice for the metric applications. -/
theorem boxes : ∃ R > (0 : ℝ), ∃ C : CrossCharts g (closedBall (0 : S) R)
    (closedBall (0 : U) R), C.A = B.A ∧ C.B = B.B ∧ C.q = B.a + B.b := by
  obtain ⟨R,hR,C,_,_,hb⟩ := B.boxes_spec
  exact ⟨R,hR,C,hb⟩

end BlockCharts
end OneSided
