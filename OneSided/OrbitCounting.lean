module

public import OneSided.ProductCoverSubdivision

/-!
# Polynomial counting by coding two contracting tails

Two points on the same stable and unstable leaves, with both intrinsic
distances bounded by R, are distinguished by finitely many observations
around time zero. The number of observations is logarithmic in R. This
does not use growth estimates for volumes of balls in either foliation.
-/

@[expose] public section
noncomputable section
open Function Set Metric
namespace OneSided.ProductCover
variable {M : Type} [MetricSpace M] [CompactSpace M] {g : M ≃ₜ M}

/-- A single finite alphabet for the two halves of an orbit. -/
theorem finite_labels {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∃ label : M → Fin k, ∀ x y, label x = label y → dist x y ≤ ε := by
  classical
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x : M => ball x (ε/2)) (fun _ => isOpen_ball)
    (fun x _ => mem_iUnion.mpr ⟨x,mem_ball_self (half_pos hε)⟩)
  have h (x : M) : ∃ i : s, dist x i.val < ε/2 := by
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    exact ⟨⟨y,hy⟩,hxy⟩
  choose c hc using h
  let e := Fintype.equivFin s
  refine ⟨_,e ∘ c,?_⟩
  intro x y he
  have he' := e.injective he
  have ha := hc x
  rw [he'] at ha
  exact (dist_triangle_right x y (c y).val).trans
    ((add_le_add ha.le (hc y).le).trans_eq (add_halves ε))

variable (A : PathAtlas g) (U : PathAtlas g.symm)

/-- Pair the forward and backward labels at a given time. -/
def itinerary (g : M ≃ₜ M) {k : ℕ} (label : M → Fin k) (m : ℕ) (x : M) :
    Fin m → Fin k × Fin k := fun i => (label (g^[i.val] x), label (g.symm^[i.val] x))

/-- Membership in a rectangle of intrinsic radius R at the intersection
of a stable leaf and an unstable leaf. -/
def TwoTails (A : PathAtlas g) (U : PathAtlas g.symm) (x y : M) (R : ℝ) (z : M) : Prop :=
  Reach g A.θ R z x ∧ Reach g.symm U.θ R z y

omit [CompactSpace M] in
theorem distinguish {k : ℕ} {label : M → Fin k}
    (hl : ∀ x y, label x = label y → dist x y ≤ A.γ)
    {R : ℝ} (hR : 0 ≤ R) {m : ℕ} (hm : max A.θ U.θ ^ m * R ≤ A.γ / 2)
    {x y z w : M} (hz : TwoTails A U x y R z) (hw : TwoTails A U x y R w)
    (he : itinerary g label m z = itinerary g label m w) : z = w := by
  have hall (n : ℕ) : dist (g^[n] z) (g^[n] w) ≤ A.γ ∧
      dist (g.symm^[n] z) (g.symm^[n] w) ≤ A.γ := by
    by_cases hn : n < m
    · have eqn := congrFun he ⟨n,hn⟩
      exact ⟨hl _ _ (congrArg Prod.fst eqn),hl _ _ (congrArg Prod.snd eqn)⟩
    have hθ : 0 ≤ max A.θ U.θ := A.nonneg.trans (le_max_left _ _)
    have hb := (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hθ
      (max_le A.lt.le U.lt.le) (le_of_not_gt hn)) hR).trans hm
    have hs := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ A.nonneg
      (le_max_left A.θ U.θ) n) hR).trans hb
    have hu := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ U.nonneg
      (le_max_right A.θ U.θ) n) hR).trans hb
    exact ⟨(dist_triangle_right _ _ (g^[n] x)).trans
      ((add_le_add ((hz.1.estimate n).trans hs) ((hw.1.estimate n).trans hs)).trans_eq
        (add_halves _)), (dist_triangle_right _ _ (g.symm^[n] y)).trans
      ((add_le_add ((hz.2.estimate n).trans hu) ((hw.2.estimate n).trans hu)).trans_eq
        (add_halves _))⟩
  apply A.toOrbitRates.expansive.2
  intro n
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast,Dynamics.homeomorph_zpow_natCast_eq_iterate,
      Dynamics.homeomorph_zpow_natCast_eq_iterate]
    exact (hall n).1
  | negSucc n =>
    change dist ((g ^ (-((n+1 : ℕ) : ℤ))) z) ((g ^ (-((n+1 : ℕ) : ℤ))) w) ≤ _
    rw [← Dynamics.homeomorph_symm_zpow_apply,← Dynamics.homeomorph_symm_zpow_apply,
      Dynamics.homeomorph_zpow_natCast_eq_iterate,Dynamics.homeomorph_zpow_natCast_eq_iterate]
    exact (hall (n+1)).2

/-- A uniform polynomial bound for any finite family with the same tails. -/
theorem count_two_tails :
    ∃ C p : ℝ, 0 < C ∧ 0 < p ∧ ∀ x y : M, ∀ R : ℝ, 1 ≤ R →
      ∀ (s : Finset M), (∀ z ∈ s, TwoTails A U x y R z) → (s.card : ℝ) ≤ C * R^p := by
  classical
  obtain ⟨k,label,hl⟩ := finite_labels (M := M) A.radius_pos
  have ht : 0 < A.θ := by
    by_contra! hn
    have he := le_antisymm hn A.nonneg
    have hh := A.product
    rw [he,mul_zero] at hh
    exact zero_lt_one.not_ge hh
  have hθ : 0 < max A.θ U.θ := ht.trans_le (le_max_left _ _)
  obtain ⟨C,p,hC,hp,h⟩ := contraction_time hθ
    (max_lt A.lt U.lt) (le_max_left 1 ((k : ℝ)*k))
    (lt_min (half_pos A.radius_pos) zero_lt_one) (min_le_right _ _)
  refine ⟨C,p,hC,hp,?_⟩
  intro x y R hR s hs
  obtain ⟨m,hm,hbound⟩ := h R hR
  let code : s → Fin m → Fin k × Fin k := fun z => itinerary g label m z.val
  have hi : Injective code := by
    intro z w he
    exact Subtype.ext (distinguish A U hl (zero_le_one.trans hR)
      (hm.trans (min_le_left _ _)) (hs _ z.property) (hs _ w.property) he)
  have hcard := Fintype.card_le_of_injective code hi
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at hcard
  have hn : (s.card : ℝ) ≤ ((k : ℝ)*k)^m := by exact_mod_cast hcard
  exact hn.trans ((pow_le_pow_left₀ (by positivity) (le_max_right _ _) _).trans hbound)

end OneSided.ProductCover
