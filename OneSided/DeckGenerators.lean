module

public import OneSided.LiftNeighborhoods
public import Mathlib.GroupTheory.Finiteness

/-!
# Finite generation from the bounded fiber estimate

Compactness gives a single projected-speed budget whose open translates
cover the universal cover. An overlap yields a generator at twice this
budget. The connectedness argument only uses openness of the translates.
-/

@[expose] public section
open Function Set Metric Topology
namespace OneSided.ProductCover

variable {E : Type*} [TopologicalSpace E] {M : Type} [MetricSpace M]
    {p : E → M} (o : E)

/-- The transformations which have displacement at most D in the
projected-speed sense. -/
def deckBall (p : E → M) (o : E) (D : ℝ) : Set (deck p) :=
  {u | u • o ∈ LiftBall p o D}

theorem deck_count [PreconnectedSpace E] (hp : IsCoveringMap p) {D K : ℝ}
    (bound : let s := LiftBall p o D ∩ p ⁻¹' {p o}
             s.Finite ∧ (s.ncard : ℝ) ≤ K) :
    (deckBall p o D).Finite ∧ ((deckBall p o D).ncard : ℝ) ≤ K := by
  let eval := fun u : deck p => u • o
  have inj : InjOn eval (deckBall p o D) := (deck_injective hp o).injOn
  have maps : MapsTo eval (deckBall p o D) (LiftBall p o D ∩ p ⁻¹' {p o}) :=
    fun u hu => ⟨hu,deck.proj_smul u o⟩
  exact ⟨Set.Finite.of_injOn maps inj bound.1,
    (Nat.cast_le.mpr (ncard_le_ncard_of_injOn eval (fun _ hu => maps hu) inj bound.1)).trans bound.2⟩

variable [CompactSpace M] (hq : IsQuotientCoveringMap p (deck p))
    (hn : ∀ e : E, ∃ R : ℝ, 0 < R ∧ LiftBall p o R ∈ 𝓝 e)
include hq hn

theorem bounded_domain :
    ∃ R : ℝ, 0 < R ∧ o ∈ interior (LiftBall p o R) ∧
      ∀ e : E, ∃ u : deck p, u⁻¹ • e ∈ interior (LiftBall p o R) := by
  choose r hr hball using hn
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover
    (fun e : E => p '' interior (LiftBall p o (r e)))
    (fun _ => hq.isCoveringMap.isOpenMap _ isOpen_interior)
    (by
      intro y _
      obtain ⟨e,rfl⟩ := hq.surjective y
      exact mem_iUnion.mpr ⟨e,e,mem_interior_iff_mem_nhds.mpr (hball e),rfl⟩)
  obtain ⟨D,hD⟩ := (s.finite_toSet.image r).bddAbove
  let R := max D (r o)
  have grow {a : ℝ} (ha : a ≤ R) : interior (LiftBall p o a) ⊆ interior (LiftBall p o R) :=
    interior_mono (fun _ hx => LiftBall.mono hx ha)
  refine ⟨R,(hr o).trans_le (le_max_right _ _),grow (le_max_right _ _)
    (mem_interior_iff_mem_nhds.mpr (hball o)),?_⟩
  intro e
  obtain ⟨i,hi,w,hw,he⟩ := mem_iUnion₂.mp (hs (mem_univ (p e)))
  obtain ⟨u,hu⟩ := hq.apply_eq_iff_mem_orbit.mp he.symm
  refine ⟨u,?_⟩
  rw [← hu,inv_smul_smul]
  exact grow ((hD (mem_image_of_mem r hi)).trans (le_max_left _ _)) hw

theorem deck_fg [PreconnectedSpace E]
    (fin : ∀ D : ℝ, 0 < D → (deckBall p o D).Finite) : Group.FG (deck p) := by
  classical
  obtain ⟨R,hR,ho,cover⟩ := bounded_domain o hq hn
  let S := deckBall p o (R+R)
  let H := Subgroup.closure S
  refine Group.fg_iff.mpr ⟨S,?_,fin _ (add_pos hR hR)⟩
  let V := interior (LiftBall p o R)
  let T (u : deck p) := (fun e : E => u⁻¹ • e) ⁻¹' V
  have op (u : deck p) : IsOpen (T u) :=
    isOpen_interior.preimage (continuous_const_smul u⁻¹)
  have gen {u v : deck p} {e : E} (hu : e ∈ T u) (hv : e ∈ T v) : u⁻¹ * v ∈ H := by
    apply Subgroup.subset_closure
    change (u⁻¹ * v) • o ∈ LiftBall p o (R+R)
    have h₁ : u⁻¹ • e ∈ LiftBall p o R := interior_subset (show u⁻¹ • e ∈ V from hu)
    have h₂ : v⁻¹ • e ∈ LiftBall p o R := interior_subset (show v⁻¹ • e ∈ V from hv)
    have h₃ := LiftBall.translate (u⁻¹ * v) (LiftBall.symm h₂)
    rw [mul_smul,smul_inv_smul] at h₃
    exact LiftBall.join h₁ h₃ hR hR
  apply top_unique
  intro g _
  change g ∈ H
  by_contra hg
  let W := ⋃ u ∈ H, T u
  let Z := ⋃ v ∉ H, T v
  have hall : univ ⊆ W ∪ Z := by
    intro e _
    obtain ⟨u,hu⟩ := cover e
    exact (em (u ∈ H)).imp (fun h => mem_iUnion₂.mpr ⟨u,h,hu⟩)
      (fun h => mem_iUnion₂.mpr ⟨u,h,hu⟩)
  have h₁ : (univ ∩ W).Nonempty :=
    ⟨o,mem_univ _,mem_iUnion₂.mpr ⟨1,H.one_mem,by
      change (1 : deck p)⁻¹ • o ∈ V
      simpa only [inv_one,one_smul] using ho⟩⟩
  have h₂ : (univ ∩ Z).Nonempty :=
    ⟨g • o,mem_univ _,mem_iUnion₂.mpr ⟨g,hg,by
      change g⁻¹ • g • o ∈ V
      rwa [inv_smul_smul]⟩⟩
  obtain ⟨e,_,he,he'⟩ := isPreconnected_univ W Z (isOpen_biUnion fun u _ => op u)
    (isOpen_iUnion fun v => isOpen_iUnion fun _ => op v) hall h₁ h₂
  obtain ⟨u,hu,heu⟩ := mem_iUnion₂.mp he
  obtain ⟨v,hv,hev⟩ := mem_iUnion₂.mp he'
  have hm := H.mul_mem hu (gen heu hev)
  rw [mul_inv_cancel_left] at hm
  exact hv hm

end OneSided.ProductCover
