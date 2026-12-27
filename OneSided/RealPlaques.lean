module

public import OneSided.LeafBalls
public import OneSided.LeafDynamics
public import OneSided.GraphBox

/-!
# Constructing the plaque input on global stable sets

Only the local chart geometry and ambient orbit estimates enter below.
The bracket can be supplied directly at one scale. A separate module
obtains it from PaperLib's shadowing theorem.
-/

@[expose] public section

open Metric Set Function Filter Topology
namespace OneSided

variable {M : Type} [MetricSpace M] {g : M ≃ₜ M}

/-- The stable graph theorem and compactness furnish the short arcs. -/
noncomputable def OrbitRates.ofGraphs [CompactSpace M] (R : OrbitRates g)
    (h : LocalGraphBoxes g R.γ) : PathAtlas g := by
  let a := coreArcs_of_local_graphs h
  exact ⟨R,a.choose,a.choose_spec.choose,a.choose_spec.choose_spec.1,
    a.choose_spec.choose_spec.2.1,a.choose_spec.choose_spec.2.2⟩

/-- Fixed-scale intersections and contraction in the opposite direction.
Only ambient data occur in these assumptions. -/
structure CoreIntersections (g : M ≃ₜ M) (γ : ℝ) where
  r : ℝ
  le : r ≤ γ
  ε : ℝ
  τ : ℝ
  ε_pos : 0 < ε
  nonneg : 0 ≤ τ
  lt : τ < 1
  bracket : ∀ x y, dist x y < ε →
    (orbitCore g r x ∩ orbitCore g.symm r y).Nonempty
  backward : ∀ y w, w ∈ orbitCore g.symm r y → ∀ n : ℕ,
    dist (g.symm^[n] w) (g.symm^[n] y) ≤ τ ^ n * dist w y

namespace PathAtlas

variable [CompactSpace M] (A : PathAtlas g) (B : CoreIntersections g A.γ)

/-- Lift all orbit cores into the actual stable carriers at one intrinsic scale. -/
theorem bounded_lift : ∃ R : ℝ, ∀ x y, y ∈ orbitCore g A.γ x →
    ∃ z : OrbitLeaf A x, z.pt = y ∧ dist z (OrbitLeaf.center A x) ≤ R := by
  obtain ⟨R,hR⟩ := A.core_bound
  refine ⟨R, fun x y hy => ?_⟩
  have h := hR x y hy
  exact ⟨⟨y,A.asymptotic h⟩,rfl, OrbitLeaf.dist_le _ _ h.symm⟩

/-- The local lift, intrinsic contraction and equivariance fields are theorems. -/
noncomputable def brackets (B : CoreIntersections g A.γ) :
    OrbitBrackets g (OrbitLeaf A) (OrbitLeaf.center A) (fun _ => OrbitLeaf.pt) where
  γ := B.r
  ε := B.ε
  θ := A.θ
  τ := B.τ
  ε_pos := B.ε_pos
  θ_nonneg := A.nonneg
  θ_lt := A.lt
  τ_nonneg := B.nonneg
  τ_lt := B.lt
  bracket := B.bracket
  lift := by
    obtain ⟨R,hR⟩ := A.bounded_lift
    exact fun _ _ => ⟨R,Eventually.of_forall fun _ h => hR _ _ (fun n => (h n).trans B.le)⟩
  unstable := B.backward
  advance := fun _ => OrbitLeaf.advance
  inclusion := fun _ _ => rfl
  contract := fun x z => OrbitLeaf.contract z (OrbitLeaf.center A x)

/-- No intrinsic chart, path, properness or lift field is supplied here. -/
noncomputable def plaques (B : CoreIntersections g A.γ) : Plaques g where
  S := OrbitLeaf A
  o := OrbitLeaf.center A
  incl := fun _ => OrbitLeaf.pt
  center := fun _ => rfl
  cont := fun _ => OrbitLeaf.continuous_pt
  stable := fun _ p => p.stable
  paths := OrbitLeaf.segments A
  brackets := A.brackets B

/-- Identify the constructed stable leaf with the full asymptotic class. -/
theorem range_eq (x : M) :
    range ((A.plaques B).incl x) = {y | Asymptotic g y x} := by
  ext y
  constructor
  · rintro ⟨z,rfl⟩
    exact (A.plaques B).stable x z
  · exact fun h => ⟨(⟨y,h⟩ : OrbitLeaf A x), rfl⟩

/-- Local product at every intrinsic scale. -/
theorem local_product (B : CoreIntersections g A.γ) :
    LocalProduct g (OrbitLeaf A) (OrbitLeaf.center A) (fun _ => OrbitLeaf.pt) :=
  (A.plaques B).product

end PathAtlas
end OneSided
