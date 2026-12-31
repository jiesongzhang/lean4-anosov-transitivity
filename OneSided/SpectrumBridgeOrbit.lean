module

public import OneSided.SpectrumBridgeLeaf
public import OneSided.LeafDynamics

/-!
# Original-time dynamics on the intrinsic stable set of a power

Any Lipschitz map commuting with the power takes contracting arcs to
contracting arcs. At a fixed point this gives the original map on the
very same intrinsic metric used for the adapted power.
-/

@[expose] public section

open Function Metric Set Filter Topology
open scoped NNReal
namespace OneSided.SpectrumBridge

variable {M : Type} [MetricSpace M] {f g : M ≃ₜ M} {N : ℕ} {x : M}

/-- Transport an entire contracting arc through a commuting map. -/
theorem commute_reach {T : M → M} (hT : Function.Commute T g) {K : ℝ≥0} (hl : LipschitzWith K T)
    {y : M} {θ L : ℝ} (h : Reach g θ L x y) : Reach g θ (K * L) (T x) (T y) := by
  obtain ⟨c,hx,hy,hc⟩ := h
  refine ⟨T ∘ c,by rw [comp_apply,hx],by rw [comp_apply,hy],fun n a b => ?_⟩
  rw [comp_apply,comp_apply,← hT.iterate_right n,← hT.iterate_right n]
  exact ((hl.dist_le_mul _ _).trans
    (mul_le_mul_of_nonneg_left (hc n a b) K.coe_nonneg)).trans_eq (by ring)

variable [CompactSpace M]

theorem on_leaf (A : PathAtlas g) {T : M → M} (hx : T x = x)
    (hT : Function.Commute T g) (hl : LocallyLipschitz T) :
    ∃ (F : OrbitLeaf A x → OrbitLeaf A x) (K : ℝ≥0),
      LipschitzWith K F ∧ Semiconj OrbitLeaf.pt F T := by
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    isCompact_univ hl.locallyLipschitzOn
  have h (p : OrbitLeaf A x) : Asymptotic g (T p.pt) x := by
    obtain ⟨_,hp⟩ := A.finite p.stable
    have hh := commute_reach hT (lipschitzOnWith_univ.mp hK) hp
    rw [hx] at hh
    exact A.asymptotic hh
  refine ⟨fun p => ⟨T p.pt,h p⟩,K,LipschitzWith.of_dist_le_mul ?_,fun _ => rfl⟩
  intro p q
  apply OrbitLeaf.dist_le
  exact commute_reach hT (lipschitzOnWith_univ.mp hK) (p.reach_dist q)

/-- Exponential contraction on all iterates follows from contraction
of a fixed positive power and an upper Lipschitz bound for one step. -/
theorem decay_from_power {Y : Type*} [MetricSpace Y] {F : Y → Y} {K : ℝ≥0}
    (hF : LipschitzWith K F) (hN : 0 < N) {θ : ℝ} (ht : 0 < θ) (ht' : θ < 1)
    (hc : ∀ u v, dist (F^[N] u) (F^[N] v) ≤ θ * dist u v) :
    ∃ B q : ℝ, 0 ≤ B ∧ 0 ≤ q ∧ q < 1 ∧
      ∀ (n : ℕ) u v, dist (F^[n] u) (F^[n] v) ≤ B * q^n * dist u v := by
  let q := θ ^ ((N : ℝ)⁻¹)
  let B := (max 1 (K : ℝ))^N / θ
  have hq : 0 ≤ q := Real.rpow_nonneg ht.le _
  have hq' : q < 1 := Real.rpow_lt_one ht.le ht' (by positivity)
  have he : q ^ N = θ := Real.rpow_inv_natCast_pow ht.le hN.ne'
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨B,q,hb,hq,hq',fun n u v => ?_⟩
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n < N
    · apply ((hF.iterate n).dist_le_mul _ _).trans
      apply mul_le_mul_of_nonneg_right _ dist_nonneg
      rw [NNReal.coe_pow]
      have hs : (K : ℝ)^n ≤ (max 1 (K : ℝ))^N :=
        (pow_le_pow_left₀ K.coe_nonneg (le_max_right _ _) _).trans
          (pow_le_pow_right₀ (le_max_left _ _) hn.le)
      apply hs.trans
      have he' : (max 1 (K : ℝ))^N = B * q^N := by rw [he]; exact (div_mul_cancel₀ _ ht.ne').symm
      exact he'.le.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hq hq'.le hn.le) hb)
    · have hh := ih (n-N) (by omega)
      have hs : N + (n-N) = n := by omega
      rw [← hs,iterate_add_apply,iterate_add_apply,pow_add,he]
      exact ((hc _ _).trans (mul_le_mul_of_nonneg_left hh ht.le)).trans_eq (by ring)

/-- The leaf map projects to `f` at the original time scale. -/
theorem orbit_map (A : PathAtlas (power f N)) (hN : 0 < N) (hx : f x = x)
    (hf : LocallyLipschitz f) (hi : LocallyLipschitz f.symm) :
    ∃ (F : OrbitLeaf A x ≃ₜ OrbitLeaf A x) (B q : ℝ),
      Semiconj OrbitLeaf.pt F f ∧ 0 ≤ B ∧ 0 ≤ q ∧ q < 1 ∧
      ∀ (n : ℕ) u v, dist (F^[n] u) (F^[n] v) ≤ B * q^n * dist u v := by
  have hh : Function.Commute (⇑f.symm) (⇑f) := fun y => (f.left_inv y).trans (f.right_inv y).symm
  have hx' : f.symm x = x := (congrArg f.symm hx).symm.trans (f.left_inv x)
  obtain ⟨F,K,hF,hp⟩ := on_leaf A hx (Function.Commute.self_iterate _ N) hf
  obtain ⟨G,_,hG,hq⟩ := on_leaf A hx' (hh.iterate_right N) hi
  have he : LeftInverse G F := by
    intro p
    apply OrbitLeaf.ext
    rw [hq,hp,f.symm_apply_apply]
  have he' : RightInverse G F := by
    intro p
    apply OrbitLeaf.ext
    rw [hp,hq,f.apply_symm_apply]
  let T : OrbitLeaf A x ≃ₜ OrbitLeaf A x :=
    ⟨⟨F,G,he,he'⟩,hF.continuous,hG.continuous⟩
  have hc (u v : OrbitLeaf A x) : dist (F^[N] u) (F^[N] v) ≤ A.θ * dist u v := by
    apply OrbitLeaf.dist_le
    rw [hp.iterate_right N,hp.iterate_right N]
    exact (u.reach_dist v).forward
  have ht : 0 < A.θ := lt_of_not_ge fun hn =>
    (zero_lt_one.trans_le A.product).not_ge
      (mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans A.H_ge) hn)
  obtain ⟨B,q,hB,hq,hq',hc'⟩ := decay_from_power hF hN ht A.lt hc
  exact ⟨T,B,q,hp,hB,hq,hq',hc'⟩

end OneSided.SpectrumBridge
