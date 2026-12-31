module

public import OneSided.VectorModelProper
public import OneSided.VectorModelDeck
public import OneSided.CoarseDynamics

/-!
# A compatible metric invariant under the deck group

Take the maximum of the broken-arc distances over all linear holonomy
images. The identity is one of these coordinates, retaining properness.
Compact representatives and discreteness then give an orbit net.
-/

@[expose] public section
noncomputable section

namespace OneSided.AffineDeck
open Function Set Metric Topology LogCoordinates
variable {G Γ B : Type*} [Group G] [TopologicalSpace G] [Group Γ]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    (D : AffineDeck G Γ) (J : GroupChart B G)

omit [NormedSpace ℝ B] [FiniteDimensional ℝ B] in
theorem finite_hol : Finite D.hol.range := Set.finite_coe_iff.mpr D.finite

def profile (x : G) (b : D.hol.range) := b.val x

theorem profile_embedding : IsEmbedding D.profile :=
  (show LeftInverse (fun p : D.hol.range → G => p 1) D.profile from fun _ => rfl).isEmbedding
    (continuous_apply _) (continuous_pi fun b => b.val.continuous)

variable [IsTopologicalGroup G]

/-- Maximum distance over the finitely many linear coordinates. -/
@[instance_reducible] def metric : MetricSpace G :=
  letI := J.metric
  letI : Fintype D.hol.range := @Fintype.ofFinite _ D.finite_hol
  (MetricSpace.induced D.profile D.profile_embedding.injective inferInstance).replaceTopology
    D.profile_embedding.isInducing.eq_induced

def totalDist : G → G → ℝ :=
  letI := D.metric J
  dist

theorem metric_bound (g : Γ) (x y : G) :
    lengthDist J.Exp (D.B g x) (D.B g y) ≤ D.totalDist J x y := by
  let _ := J.metric
  let _ : Fintype D.hol.range := @Fintype.ofFinite _ D.finite_hol
  exact dist_le_pi_dist (D.profile x) (D.profile y) ⟨D.hol g, g, rfl⟩

theorem metric_le {x y : G} {r : ℝ}
    (h : ∀ g, lengthDist J.Exp (D.B g x) (D.B g y) ≤ r) :
    D.totalDist J x y ≤ r := by
  let _ := J.metric
  let _ : Fintype D.hol.range := @Fintype.ofFinite _ D.finite_hol
  change dist (D.profile x) (D.profile y) ≤ r
  apply (dist_pi_le_iff ((lengthDist_nonneg _ _ _).trans (h 1))).mpr
  rintro ⟨_,g,rfl⟩
  exact h g

theorem invariant_left (a x y : G) : D.totalDist J (a*x) (a*y) = D.totalDist J x y := by
  have h (u v w : G) : D.totalDist J (u*v) (u*w) ≤ D.totalDist J v w := by
    apply D.metric_le
    intro g
    rw [map_mul, map_mul, lengthDist_mul]
    exact D.metric_bound J _ _ _
  exact le_antisymm (h a x y) (by simpa using h a⁻¹ (a*x) (a*y))

theorem invariant_deck (g : Γ) (x y : G) :
    D.totalDist J (D.act g x) (D.act g y) = D.totalDist J x y := by
  have h (k : Γ) (v w : G) : D.totalDist J (D.act k v) (D.act k w) ≤ D.totalDist J v w := by
    apply D.metric_le
    intro a
    rw [act, act, map_mul, map_mul, lengthDist_mul, ← D.part_mul, ← D.part_mul]
    exact D.metric_bound J _ _ _
  apply le_antisymm (h g x y)
  simpa only [← D.mul_act, inv_mul_cancel, D.one_act] using h g⁻¹ (D.act g x) (D.act g y)

theorem metric_left : letI := D.metric J; IsIsometricSMul G G :=
  letI := D.metric J
  ⟨fun g => Isometry.of_dist_eq (D.invariant_left J g)⟩

theorem metric_deck : letI := D.metric J; letI := D.action; IsIsometricSMul Γ G :=
  letI := D.metric J
  letI := D.action
  ⟨fun g => Isometry.of_dist_eq (D.invariant_deck J g)⟩

theorem metric_proper : letI := D.metric J; ProperSpace G := by
  have hc (x : G) (r : ℝ) : IsCompact {y | lengthDist J.Exp y x ≤ r} := by
    let _ := J.metric
    have : ProperSpace G := J.proper_ambient
    exact isCompact_closedBall x r
  let _ := D.metric J
  constructor
  intro x r
  apply (hc x r).of_isClosed_subset isClosed_closedBall
  intro y hy
  have h1 (v : G) : D.B 1 v = v := DFunLike.congr_fun (map_one D.hol) v
  have hb := D.metric_bound J 1 y x
  rw [h1, h1] at hb
  exact hb.trans (mem_closedBall.mp hy)

theorem orbitNet (hk : ∃ K : Set G, IsCompact K ∧ ∀ y, ∃ g : Γ, ∃ x ∈ K, D.act g x = y) :
    letI := D.metric J
    letI := D.action
    Nonempty (OrbitNet Γ G) := by
  let _ := D.metric J
  let _ := D.action
  have : IsIsometricSMul Γ G := D.metric_deck J
  have : ProperSpace G := D.metric_proper J
  refine ⟨1, ?_, ?_⟩
  · intro R
    apply (D.finite_offsets (isCompact_closedBall (1 : G) R)).subset
    intro g hg
    change dist (D.act g 1) 1 ≤ R at hg
    exact mem_closedBall.mpr (by simpa only [act, map_one, mul_one] using hg)
  · obtain ⟨K, hK, h⟩ := hk
    obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn
      (continuous_id.dist continuous_const).continuousOn (f := fun x => dist x (1 : G))
    refine ⟨R, fun y => ?_⟩
    obtain ⟨g,x,hx,rfl⟩ := h y
    refine ⟨g, ?_⟩
    change dist (g • x) (g • (1 : G)) ≤ R
    rw [dist_smul]
    simpa only [Real.norm_of_nonneg dist_nonneg] using hR x hx

end OneSided.AffineDeck
