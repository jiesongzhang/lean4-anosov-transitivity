module

public import OneSided.VectorModelRealization

/-!
# Span of a uniform lattice and coordinates on its graph

Logarithms of a cocompact subgroup span the entire vector space.
Projecting powers to successive central layers detects any missing
linear direction.
-/

@[expose] public section
noncomputable section
namespace OneSided.LogCoordinates.GroupChart
open Function Set Subgroup Module

variable {G W : Type*} [Group G] [TopologicalSpace G] [NormedAddCommGroup W]
    [NormedSpace ℝ W] (P : GroupChart W G)

def squareChart : GroupChart (W × W) (G × G) where
  Exp := P.Exp.prodCongr P.Exp
  zero := Prod.ext P.zero P.zero
  line v s t := Prod.ext (P.line v.1 s t) (P.line v.2 s t)
  smooth := by
    have h : ContDiff ℝ 1 (id : (W × W) × (W × W) → (W × W) × (W × W)) := contDiff_id
    exact (P.smooth.comp (h.fst.fst.prodMk h.snd.fst)).prodMk
      (P.smooth.comp (h.fst.snd.prodMk h.snd.snd))

variable [FiniteDimensional ℝ W] [Group.IsNilpotent G] {N : Type*} [Group N]
    (i : N →* G) (hk : ∃ K : Set G, IsCompact K ∧ ∀ y, ∃ n, ∃ x ∈ K, i n * x = y)

include hk in
theorem log_span (U : Submodule ℝ W) (h : ∀ n, P.Exp.symm (i n) ∈ U) (v : W) : v ∈ U := by
  obtain ⟨K,hK,hc⟩ := hk
  obtain ⟨r,hr⟩ := Group.IsNilpotent.nilpotent G
  have hv : v ∈ P.centralSpace r := (P.mem_centerStep r v).mp (by simp [centerStep, hr])
  clear hr
  induction r generalizing v with
  | zero =>
    rw [centralSpace, Submodule.mem_bot] at hv
    rw [hv]
    exact U.zero_mem
  | succ r ih =>
    apply P.bounded_mod hK
    intro m
    obtain ⟨n,y,hy,he⟩ := hc (P.Exp ((m:ℝ) • v))
    refine ⟨y,hy,?_⟩
    have h' : P.Exp.symm y - (-P.Exp.symm (i n) + (m:ℝ) • v) ∈ P.centralSpace r := by
      rw [← P.linearCosets r, P.central_add r (P.linearCosets r) _ _
        ((P.centralSpace _).smul_mem _ hv), P.neg, Homeomorph.apply_symm_apply,
        Homeomorph.apply_symm_apply, ← he, inv_mul_cancel_left]
    have h'' := U.sub_mem (ih _ h') (h n)
    convert h'' using 1
    abel

omit [Group.IsNilpotent G] [FiniteDimensional ℝ W] [NormedSpace ℝ W] in
theorem discrete_graph (hi : Injective i) (hd : IsDiscrete (i.range : Set G)) (t : N ≃* N) :
    IsDiscrete ((i.prod (i.comp t.toMonoidHom)).range : Set (G × G)) := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  rintro _ ⟨n,rfl⟩
  obtain ⟨U,ho,hU⟩ := isDiscrete_iff_forall_mem_exists_isOpen.mp hd _ ⟨n,rfl⟩
  refine ⟨Prod.fst ⁻¹' U, ho.preimage continuous_fst, ?_⟩
  ext y
  constructor
  · rintro ⟨hy,⟨m,rfl⟩⟩
    have he : i m ∈ U ∩ (i.range : Set G) := ⟨hy, ⟨m,rfl⟩⟩
    rw [hU, Set.mem_singleton_iff, hi.eq_iff] at he
    rw [he]
    rfl
  · rintro rfl
    have he : i n ∈ U ∩ (i.range : Set G) := by rw [hU]; rfl
    exact ⟨he.1,⟨n,rfl⟩⟩

end OneSided.LogCoordinates.GroupChart
