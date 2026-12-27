module

public import OneSided.Bracket
public import OneSided.Radial

/-!
# Local product structure and the last point of the basin

The source leaf is a proper metric space with a continuous inclusion in the
ambient manifold. Minimizing segments also yield radial approximation at the boundary.
-/

@[expose] public section

open Function Set Metric Filter Topology
namespace OneSided

variable {M : Type} [MetricSpace M]

/-- Intrinsic stable leaves, and the two local intersections in a product box. -/
structure Plaques (g : M ≃ₜ M) where
  S : M → Type
  [metric : ∀ x, MetricSpace (S x)]
  [proper : ∀ x, ProperSpace (S x)]
  o : ∀ x, S x
  incl : ∀ x, S x → M
  center : ∀ x, incl x (o x) = x
  cont : ∀ x, Continuous (incl x)
  stable : ∀ x z, Asymptotic g (incl x z) x
  paths : ∀ x, HasSegments (S x)
  brackets : OrbitBrackets g S o incl

attribute [instance] Plaques.metric Plaques.proper

variable {g : M ≃ₜ M} [CompactSpace M] (P : Repeller g)

/-- Obtain both directions of small intrinsic intersection from one fixed-scale
orbit bracket, using compactness and forward contraction. -/
theorem Plaques.product (W : Plaques g) : LocalProduct g W.S W.o W.incl :=
  W.brackets.localProduct

/-- Uniform backward entrance from the trapping neighborhood. -/
theorem Repeller.entrance {U : Set M} (hu : IsOpen U) (hr : P.R ⊆ U) :
    ∃ n : ℕ, ∀ x, g^[n] x ∈ P.V → x ∈ U := by
  let F := fun n : ℕ => (g^[n] ⁻¹' closure P.V) ∩ Uᶜ
  have hclosed (n) : IsClosed (F n) :=
    (isClosed_closure.preimage (g.continuous.iterate n)).inter hu.isClosed_compl
  have hb (n : ℕ) (x : M) (h : g^[n+1] x ∈ closure P.V) : g^[n] x ∈ P.V := by
    rw [iterate_succ_apply'] at h
    simpa using P.trapping h
  have hd (n) : F (n+1) ⊆ F n := fun x hx => ⟨subset_closure (hb n x hx.1), hx.2⟩
  by_contra! h
  have hn (n) : (F n).Nonempty := by
    obtain ⟨x,hx,hx'⟩ := h n
    exact ⟨x, subset_closure hx, hx'⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    F hd hn (hclosed 0).isCompact hclosed
  have hall := mem_iInter.mp hx
  exact (hall 0).2 (hr (P.maximal x fun n => hb n x (hall (n+1)).1))

/-- Every basin point lies on the unstable leaf of a point in the repeller. -/
theorem Repeller.access (W : Plaques g) {y : M} (hy : y ∈ P.basin) :
    ∃ p ∈ P.R, Asymptotic g.symm y p := by
  choose U ho ha hprod using fun a => W.product a 1 zero_lt_one
  let O := ⋃ a ∈ P.R, U a
  obtain ⟨n,hn⟩ := P.entrance (U := O)
    (isOpen_biUnion fun i _ => ho i) (fun a h => mem_iUnion₂.mpr ⟨a,h,ha a⟩)
  obtain ⟨m,hm⟩ := P.mem_basin.mp hy
  let k := n + m
  have he : LeftInverse (⇑g) (⇑g.symm) := g.right_inv
  have hmem : g.symm^[k] y ∈ O := by
    apply hn
    rw [show k = n + m from rfl, iterate_add_apply, he.iterate n]
    exact hm
  obtain ⟨a,har,hay⟩ := mem_iUnion₂.mp hmem
  obtain ⟨z,_,hz⟩ := (hprod a _ hay).2
  refine ⟨g^[k] (W.incl a z), P.forward_mem (P.stable har (W.stable a z)) k, ?_⟩
  unfold Asymptotic
  apply (tendsto_add_atTop_iff_nat k).mp
  have he' : LeftInverse (⇑g.symm) (⇑g) := g.left_inv
  simp only [iterate_add_apply, he'.iterate k (W.incl a z)]
  exact hz

/-- An exact first boundary radius in a stable leaf. -/
structure Edge (P : Repeller g) (W : Plaques g) (y : M) (r₀ : ℝ) where
  z : W.S y
  outside : W.incl y z ∉ P.basin
  pos : 0 < dist z (W.o y)
  small : dist z (W.o y) < r₀
  inside : ∀ w, dist w (W.o y) < dist z (W.o y) → W.incl y w ∈ P.basin

theorem Repeller.edge [PreconnectedSpace M] (W : Plaques g) {r₀ : ℝ} (hr : 0 < r₀) :
    ∃ y ∈ P.basin, Nonempty (Edge P W y r₀) := by
  obtain ⟨a,ha,ha'⟩ := P.boundary
  obtain ⟨U,hu,hau,hprod⟩ := W.product a r₀ hr
  obtain ⟨y,hyu,hy⟩ := mem_closure_iff.mp ha U hu hau
  obtain ⟨w,hw,haw⟩ := (hprod y hyu).1
  have hout : W.incl y w ∉ P.basin := fun h => ha' (P.unstable h haw)
  let F := closedBall (W.o y) r₀ ∩ W.incl y ⁻¹' P.basinᶜ
  have hc : IsCompact F := (isCompact_closedBall _ _).inter_right
    (P.open_basin.isClosed_compl.preimage (W.cont y))
  obtain ⟨z,hz,hm⟩ := hc.exists_isMinOn ⟨w, ball_subset_closedBall hw, hout⟩
    (continuous_id.dist continuous_const : Continuous fun x => dist x (W.o y)).continuousOn
  have hsmall := lt_of_le_of_lt (hm (show w ∈ F from ⟨ball_subset_closedBall hw,hout⟩))
    (mem_ball.mp hw)
  have hne : z ≠ W.o y := by
    rintro rfl
    exact hz.2 (by rwa [W.center])
  refine ⟨y, hy, ⟨z, hz.2, dist_pos.mpr hne, hsmall, ?_⟩⟩
  intro x hx
  by_contra h
  exact (not_le.mpr hx) (hm (show x ∈ F from ⟨(hx.trans hsmall).le,h⟩))

end OneSided
