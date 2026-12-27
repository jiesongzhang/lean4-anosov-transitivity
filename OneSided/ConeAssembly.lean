module

public import OneSided.Cone

/-!
# Assembling a cone chain from fast and slow estimates

At step `i` the fast height `u i` is positive and dominates the slow height
`v i`. The final image lies in a narrower cone. Closeness of the endpoint
heights places it inside the starting cone. Normalizing the heights at the
two ends costs a factor of `2 * B` over the entire segment.
-/

@[expose] public section

namespace OneSided.ConeChain

variable {M E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : M → M} {F : M → E ≃L[ℝ] E} {p : M} {k : ℕ}
  (u v : ℕ → (E →L[ℝ] E) → ℝ) {a c t B ε : ℝ}

/-- The narrowed terminal cone is contained in the initial cone if the
two endpoint heights differ by at most a sufficiently small multiple of
the ambient norm. -/
theorem endpoint_of_close (ht : 0 ≤ t) (he : 0 ≤ ε) (hsmall : 4 * ε < 1 - t)
    (hend : ∀ X, ‖X‖ ≤ u k X + v k X)
    (hu : ∀ X, |u 0 X - u k X| ≤ ε * ‖X‖)
    (hv : ∀ X, |v 0 X - v k X| ≤ ε * ‖X‖)
    (X : E →L[ℝ] E) (hpos : 0 < u k X) (hcone : v k X ≤ t * u k X) :
    0 < u 0 X ∧ v 0 X ≤ u 0 X := by
  have ht' : t ≤ 1 := by linarith
  have hnorm : ‖X‖ ≤ 2 * u k X := by
    linarith [hend X, mul_le_mul_of_nonneg_right ht' hpos.le]
  have hmargin : 2 * (ε * ‖X‖) < (1 - t) * u k X := by
    linarith only [mul_lt_mul_of_pos_right hsmall hpos, mul_le_mul_of_nonneg_left hnorm he]
  have hu' := (abs_le.mp (hu X)).1
  have hv' := (abs_le.mp (hv X)).2
  constructor
  · linarith only [hmargin, hu', mul_nonneg ht hpos.le, hpos]
  · linarith only [hcone, hmargin, hu', hv']

private theorem prod_rescale (d : ℕ → ℝ) (hd : ∀ i, 0 < d i) (a : ℝ) (n : ℕ) :
    (∏ i ∈ Finset.range n, a * d (i + 1) / d i) = a ^ n * d n / d 0 := by
  induction n with
  | zero => simp [(hd 0).ne']
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, pow_succ]
    field_simp [(hd n).ne', (hd 0).ne']

/-- A test with a direct inclusion of the narrowed terminal cone. It only
requires one-step estimates on vectors in the current cone. No positivity
or triangle inequality away from those vectors is assumed. -/
theorem of_narrowing (hk : 0 < k) (ha : 1 < a) (hc : c ≤ t * a)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hB : 0 < B) (hg : 2 * B < a ^ k)
    (hstart : ∃ X, 0 < u 0 X ∧ v 0 X ≤ u 0 X)
    (h0 : ∀ X, ‖X‖ ≤ u 0 X + v 0 X)
    (hbound : ∀ X, u k X ≤ B * ‖X‖)
    (hclose : ∀ X, 0 < u k X → v k X ≤ t * u k X → 0 < u 0 X ∧ v 0 X ≤ u 0 X)
    (hstep : ∀ i < k, ∀ X, 0 < u i X → v i X ≤ u i X →
      a * u i X ≤ u (i + 1) (Ad (F (g^[i] p)) X) ∧
      v (i + 1) (Ad (F (g^[i] p)) X) ≤ c * u i X) :
    ConeChain g F p k := by
  have ha' := zero_lt_one.trans ha
  let K : ℕ → Set (E →L[ℝ] E) := fun i =>
    {X | 0 < u i X ∧ v i X ≤ u i X ∧ (i = k → v i X ≤ t * u i X)}
  have hmap (i : ℕ) (hi : i < k) (X : E →L[ℝ] E) (hx : X ∈ K i) :
      Ad (F (g^[i] p)) X ∈ K (i + 1) ∧ a * u i X ≤ u (i + 1) (Ad (F (g^[i] p)) X) := by
    obtain ⟨hfast, hslow⟩ := hstep i hi X hx.1 hx.2.1
    have hpos := (mul_pos ha' hx.1).trans_le hfast
    have hnarrow : v (i + 1) (Ad (F (g^[i] p)) X) ≤ t * u (i + 1) (Ad (F (g^[i] p)) X) := by
      apply (hslow.trans (mul_le_mul_of_nonneg_right hc hx.1.le)).trans
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hfast ht
    have hwide := hnarrow.trans (mul_le_of_le_one_left hpos.le ht')
    exact ⟨⟨hpos, hwide, fun _ => hnarrow⟩, hfast⟩
  let d : ℕ → ℝ := fun i => if i = 0 then 2 else B⁻¹
  have hd (i : ℕ) : 0 < d i := by
    unfold d
    split <;> positivity
  have hd0 : d 0 = 2 := by simp [d]
  have hdk : d k = B⁻¹ := by simp [d, hk.ne']
  refine ⟨K, fun i X => d i * u i X, fun i => a * d (i + 1) / d i,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨X, hx, hv⟩ := hstart
    exact ⟨X, hx, hv, fun h => (hk.ne h).elim⟩
  · intro hz
    have hzero (i : ℕ) (hi : i ≤ k) : 0 ∈ K i := by
      induction i with
      | zero => exact hz
      | succ i ih =>
        have h := (hmap i hi 0 (ih (Nat.le_of_succ_le hi))).1
        rwa [show Ad (F (g^[i] p)) 0 = 0 by ext x; simp [Ad]] at h
    have hle := hbound 0
    rw [norm_zero, mul_zero] at hle
    exact ((hzero k le_rfl).1).not_ge hle
  · intro X hx
    obtain ⟨hpos, hslow⟩ := hclose X hx.1 (hx.2.2 rfl)
    exact ⟨hpos, hslow, fun h => (hk.ne h).elim⟩
  · intro X hx
    change ‖X‖ ≤ d 0 * u 0 X
    rw [hd0]
    linarith only [h0 X, hx.2.1]
  · intro X _
    change d k * u k X ≤ ‖X‖
    rw [hdk, inv_mul_le_iff₀ hB]
    exact hbound X
  · rw [prod_rescale d hd, hd0, hdk, lt_div_iff₀ (by norm_num : (0 : ℝ) < 2),
      ← div_eq_mul_inv, lt_div_iff₀ hB, one_mul]
    exact hg
  · intro i hi
    refine ⟨div_nonneg (mul_nonneg ha'.le (hd _).le) (hd _).le, ?_⟩
    intro X hx
    obtain ⟨hm, hf⟩ := hmap i hi X hx
    refine ⟨hm, ?_⟩
    rw [← mul_assoc, div_mul_cancel₀ _ (hd i).ne', mul_comm a, mul_assoc]
    exact mul_le_mul_of_nonneg_left hf (hd _).le

/-- Fast and slow one-step bounds on the wide cones, with closeness of the
endpoint heights, give a finite cone chain along the comparison orbit. -/
theorem of_estimates (hk : 0 < k) (ha : 1 < a) (hc : c ≤ t * a)
    (ht : 0 ≤ t) (hB : 0 < B) (hg : 2 * B < a ^ k)
    (he : 0 ≤ ε) (hsmall : 4 * ε < 1 - t)
    (hstart : ∃ X, 0 < u 0 X ∧ v 0 X ≤ u 0 X)
    (h0 : ∀ X, ‖X‖ ≤ u 0 X + v 0 X)
    (hend : ∀ X, ‖X‖ ≤ u k X + v k X)
    (hbound : ∀ X, u k X ≤ B * ‖X‖)
    (hu : ∀ X, |u 0 X - u k X| ≤ ε * ‖X‖)
    (hv : ∀ X, |v 0 X - v k X| ≤ ε * ‖X‖)
    (hstep : ∀ i < k, ∀ X, 0 < u i X → v i X ≤ u i X →
      a * u i X ≤ u (i + 1) (Ad (F (g^[i] p)) X) ∧
      v (i + 1) (Ad (F (g^[i] p)) X) ≤ c * u i X) :
    ConeChain g F p k :=
  of_narrowing u v hk ha hc ht (by linarith) hB hg hstart h0 hbound
    (endpoint_of_close u v ht he hsmall hend hu hv) hstep

end OneSided.ConeChain
