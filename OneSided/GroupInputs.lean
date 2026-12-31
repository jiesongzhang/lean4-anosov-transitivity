module

public import OneSided.SpectrumBridgeLattice
public import OneSided.VectorModelGraph
public import OneSided.FundamentalGrowth

/-!
# Two explicit group-theoretic statements used in the reduction

These statements are propositions, not new axioms. The first is the
polynomial growth theorem of Gromov in the needed direction. The
second is the real Malcev completion theorem in a finite-kernel form
for finitely generated nilpotent groups. Automorphism extension is
proved separately. Neither statement refers to dynamics or manifolds.
-/

@[expose] public section
open Function Set
open scoped Pointwise
namespace OneSided

def GrowthTheorem : Prop :=
  ∀ (Γ : Type) [Group Γ] (d : ℕ), PolynomialGrowth Γ d → Group.IsVirtuallyNilpotent Γ

def CompletionTheorem : Prop :=
  ∀ (Γ : Type) [Group Γ] [Group.FG Γ] [Group.IsNilpotent Γ],
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : Group.IsNilpotent G) (d : ℕ) (_ : LogCoordinates.GroupChart (RealCoords d) G)
      (i : Γ →* G),
      Finite i.ker ∧ IsDiscrete (i.range : Set G) ∧
      (∃ K : Set G, IsCompact K ∧ ∀ y, ∃ n, ∃ x ∈ K, i n * x = y)

variable {Γ Δ : Type*} [Group Γ] [Group Δ]

theorem PolynomialGrowth.transfer {d : ℕ} (h : PolynomialGrowth Γ d) (e : Γ ≃* Δ) :
    PolynomialGrowth Δ d := by
  have : Group.FG Γ := h.1
  refine ⟨Group.fg_of_surjective (f := e.toMonoidHom) e.surjective,fun S hs => ?_⟩
  obtain ⟨C,hC,hb⟩ := h.2 (e.symm '' S) (hs.image _)
  refine ⟨C,hC,fun n => ?_⟩
  have maps (k : ℕ) : MapsTo e.symm (wordBall S k) (wordBall (e.symm '' S) k) := by
    induction k with
    | zero =>
      intro a ha
      simp only [wordBall,pow_zero,Set.mem_one] at ha ⊢
      rw [ha,map_one]
    | succ k ih =>
      intro a ha
      rw [wordBall,pow_succ,Set.mem_mul] at ha ⊢
      obtain ⟨b,hb,c,hc,rfl⟩ := ha
      refine ⟨e.symm b,ih hb,e.symm c,?_,(map_mul _ _ _).symm⟩
      rcases hc with rfl | hc | hc
      · exact Or.inl (map_one _)
      · exact Or.inr (Or.inl (mem_image_of_mem _ hc))
      · exact Or.inr (Or.inr (Set.mem_inv.mpr ⟨c⁻¹,hc,map_inv _ _⟩))
  obtain ⟨hf,hn⟩ := hb n
  exact ⟨Set.Finite.of_injOn (maps n) e.symm.injective.injOn hf,
    (Nat.cast_le.mpr (ncard_le_ncard_of_injOn e.symm (fun _ ha => maps n ha)
      e.symm.injective.injOn hf)).trans hn⟩

namespace ProductCover.HasQuantitativePower

variable {M : Type} [MetricSpace M] [CompactSpace M] [PreconnectedSpace M]
    {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    {p : X → M} {f : M ≃ₜ M} {F : X ≃ₜ X}
    (H : HasQuantitativePower f) (hb : SimplyConnectedBasis M)
    (hp : IsCoveringMap p) (hf : Semiconj p F f)
    {θ : deck p ≃* deck p} (ht : ∀ g x, F (g • x) = θ g • F x)
    {N : Subgroup (deck p)} [N.Characteristic]
    {G : Type} [Group G] [TopologicalSpace G] (i : N →* G)

include H hb hp hf ht

/-- A finite kernel must be trivial. Its elements would be periodic
under the induced automorphism. -/
theorem finite_kernel (hfin : Finite i.ker)
    {m : ℕ} (J : LogCoordinates.GroupChart (RealCoords m) G) :
    Injective i := by
  have hn := MalcevLattice.characteristic_mem N θ
  have stable (a : i.ker) (t : N ≃* N) : t a.val ∈ i.ker := by
    obtain ⟨k,hk,hpow⟩ := (isOfFinOrder_of_finite a).exists_pow_eq_one
    have ht : i (t a.val) ^ k = 1 := by
      rw [← map_pow,← map_pow,show a.val ^ k = 1 from congrArg Subtype.val hpow,map_one,map_one]
    obtain ⟨v,hv⟩ := J.Exp.surjective (i (t a.val))
    have h0 : (k : ℝ) • v = 0 := J.Exp.injective (by rw [J.exp_pow,hv,ht,J.zero])
    have hz := (smul_eq_zero.mp h0).resolve_left (by exact_mod_cast hk.ne')
    rw [MonoidHom.mem_ker,← hv,hz,J.zero]
  apply (MonoidHom.ker_eq_bot_iff i).mp
  apply bot_unique
  intro a ha
  have hmem (n : ℕ) : ∃ b : i.ker, b.val.val = (θ^(n : ℤ)) a.val := by
    induction n with
    | zero => exact ⟨⟨a,ha⟩,by simp⟩
    | succ n ih =>
      obtain ⟨b,hb'⟩ := ih
      have h := stable b (MalcevLattice.restrict θ hn)
      refine ⟨⟨_,h⟩,?_⟩
      change θ b.val.val = _
      rw [hb',Nat.cast_succ,add_comm,zpow_add,zpow_one]
      rfl
  choose w hw using hmem
  have step (m n : ℕ) (hm : m < n) (he : w m = w n) : a.val = 1 := by
    have he' : (θ^(m : ℤ)) a.val = (θ^(n : ℤ)) a.val := by rw [← hw,← hw,he]
    have heq : (θ^(m : ℤ)) a.val = 1 := by
      apply H.no_periodic_class hb hp hf ht (show 0 < n-m by omega)
      change IsConj _ (((θ^((n-m : ℕ) : ℤ)) * θ^(m : ℤ)) a.val)
      rw [← zpow_add,Nat.cast_sub hm.le,sub_add_cancel,he']
    exact (θ^(m : ℤ)).injective (heq.trans (map_one _).symm)
  apply Subgroup.mem_bot.mpr
  apply Subtype.ext
  by_contra hn'
  apply not_injective_infinite_finite w
  intro m n he
  exact le_antisymm (not_lt.mp (fun h => hn' (step _ _ h he.symm)))
    (not_lt.mp (fun h => hn' (step _ _ h he)))

end ProductCover.HasQuantitativePower
end OneSided
