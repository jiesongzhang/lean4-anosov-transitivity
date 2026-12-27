module

public import OneSided.Equation11
public import Mathlib.Topology.Order.Compact

/-!
# Polynomial global product structure

Proposition 7.2, on a given metric cover with a product bracket. The two
distances need only be evaluated within individual leaves. We use (7.2)
on short stable sides and a local plaque estimate on the iterated
unstable projection. The final theorem derives (7.2) as well, using
the fixed-time distortion limit and radial profiles on the cover.
The construction of the cover in Lemma 7.1 is a separate input.
-/

@[expose] public section

open Real Set
open scoped unitInterval

namespace OneSided

/-- Subdivide any oriented subinterval of a path on the unit interval.
`D` bounds the speed and `R` accounts for possible expansion. -/
private theorem chain_bound {D R ξ K : ℝ} (hD : 0 ≤ D) (hR : 1 ≤ R)
    (hξ : 0 < ξ) (hK : 0 ≤ K) (F : I → ℝ) (s t : I) (hs : F s = 0)
    (hstep : ∀ a b : I, D * |(b : ℝ) - a| * R ≤ ξ → F b ≤ F a + K) :
    F t ≤ (1 + 1 / ξ) * (1 + D) * R * K := by
  let n := ⌊D * R / ξ⌋₊ + 1
  have hn : 0 < (n : ℝ) := by unfold n; positivity
  have hRp := zero_lt_one.trans_le hR
  have hn' : (n : ℝ) ≤ (1 + 1 / ξ) * (1 + D) * R := by
    calc
      (n : ℝ) ≤ D * R / ξ + 1 := by
        unfold n
        rw [Nat.cast_add, Nat.cast_one]
        exact add_le_add (Nat.floor_le (by positivity)) le_rfl
      _ ≤ (1 + D) * R / ξ + (1 + D) * R :=
        add_le_add (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hRp.le) hξ.le)
          (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hD) hR)
      _ = _ := by ring
  let u (i : ℕ) (hi : i ≤ n) : I :=
    ⟨(1 - (i : ℝ) / n) * s + ((i : ℝ) / n) * t, by
      have h₀ : 0 ≤ (i : ℝ) / n := by positivity
      have h₁ := sub_nonneg.mpr ((div_le_one hn).mpr (Nat.cast_le.mpr hi))
      exact ⟨add_nonneg (mul_nonneg h₁ s.2.1) (mul_nonneg h₀ t.2.1),
        (add_le_add (mul_le_mul_of_nonneg_left s.2.2 h₁)
          (mul_le_mul_of_nonneg_left t.2.2 h₀)).trans (le_of_eq (by ring))⟩⟩
  have hu₀ : u 0 (Nat.zero_le n) = s := by ext; simp [u]
  have hu₁ : u n le_rfl = t := by ext; simp [u, hn.ne']
  have hsum (i : ℕ) (hi : i ≤ n) : F (u i hi) ≤ (i : ℝ) * K := by
    induction i with
    | zero => simp [hu₀, hs]
    | succ i ih =>
      have hi' := le_trans (Nat.le_succ i) hi
      rw [Nat.cast_succ, add_mul, one_mul]
      refine (hstep (u i hi') (u (i+1) hi) ?_).trans (add_le_add (ih hi') le_rfl)
      have hd : (u (i+1) hi : ℝ) - u i hi' = ((t : ℝ) - s) / n := by
        dsimp [u]
        rw [Nat.cast_add, Nat.cast_one]
        ring
      rw [hd, abs_div, abs_of_pos hn]
      have ht : |(t : ℝ) - s| ≤ 1 := abs_le.mpr (by
        constructor <;> linarith only [t.2.1, t.2.2, s.2.1, s.2.2])
      have hlt : D * R / ξ < (n : ℝ) := by
        unfold n
        rw [Nat.cast_add, Nat.cast_one]
        exact Nat.lt_floor_add_one _
      calc
        _ ≤ D * (1 / n) * R := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ht hn.le) hD) hRp.le
        _ = D * R / n := by ring
        _ ≤ ξ := (div_le_iff₀ hn).mpr (by rw [mul_comm ξ]; exact ((div_lt_iff₀ hξ).mp hlt).le)
  rw [← hu₁]
  exact (hsum n le_rfl).trans (mul_le_mul_of_nonneg_right hn' hK)

/-- A single contraction time for the whole path. -/
private theorem projection_time {θ H ξ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1)
    (hH : 1 ≤ H) (hξ : 0 < ξ) :
    ∃ B p : ℝ, 0 < B ∧ 0 < p ∧ ∀ S : ℝ, 1 ≤ S →
      ∃ m : ℕ, θ ^ m * S ≤ ξ ∧ H ^ m ≤ B * S ^ p := by
  let δ := -log θ
  let k := log H / δ
  have hδ : 0 < δ := neg_pos.mpr (log_neg hθ hθ')
  have hk : 0 ≤ k := div_nonneg (log_nonneg hH) hδ.le
  have hH' := zero_lt_one.trans_le hH
  refine ⟨exp ((|log ξ| + δ) * k), 1 + k, exp_pos _, by positivity, ?_⟩
  intro S hS
  have hS' := zero_lt_one.trans_le hS
  have hs := log_nonneg hS
  let m := ⌊(|log ξ| + log S) / δ⌋₊ + 1
  refine ⟨m, ?_, ?_⟩
  · have hm : (|log ξ| + log S) / δ < (m : ℝ) := by
      unfold m
      rw [Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    apply (log_le_log_iff (by positivity) hξ).mp
    rw [log_mul (by positivity) hS'.ne', log_pow]
    have ht := (div_lt_iff₀ hδ).mp hm
    unfold δ at ht
    linarith only [ht, neg_le_abs (log ξ)]
  · have hm : (m : ℝ) * δ ≤ |log ξ| + log S + δ := by
      unfold m
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact add_le_add ((le_div_iff₀ hδ).mp (Nat.floor_le (by positivity))) le_rfl
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow, log_mul (by positivity) (by positivity), log_exp, log_rpow hS']
    have hh := mul_le_mul_of_nonneg_right hm hk
    rw [mul_assoc, show δ * k = log H from mul_div_cancel₀ _ hδ.ne'] at hh
    linarith only [hh, hs]

/-- Eliminate both unknowns in (7.3) and (7.4), choosing εp = 1/2. -/
theorem polynomial_of_cross_bounds {A B p ε : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hp : 0 < p) (he : 0 < ε) (hep : ε * p = 1 / 2) :
    ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ ∀ D S U : ℝ, 0 ≤ D → 1 ≤ S → 1 ≤ U →
      S ≤ A * (1 + D) * U ^ ε → U ≤ B * (1 + D) * S ^ p →
      U + S ≤ C * (1 + D) ^ q := by
  let c := 2 * (log A + ε * log B)
  let r := 2 * (1 + ε)
  let q := 1 + p * r + r
  have hr : 0 < r := by unfold r; positivity
  have hq : 0 < q := by unfold q; positivity
  refine ⟨exp (log B + p * c) + exp c, q, by positivity, hq, ?_⟩
  intro D S U hD hS hU h₁ h₂
  have hs := zero_lt_one.trans_le hS
  have hu := zero_lt_one.trans_le hU
  have hd : 0 < 1 + D := by positivity
  have hl := log_nonneg (le_add_of_nonneg_right hD : 1 ≤ 1 + D)
  have h₃ := log_le_log hs h₁
  have h₄ := log_le_log hu h₂
  rw [log_mul (by positivity) (by positivity), log_mul hA.ne' hd.ne', log_rpow hu] at h₃
  rw [log_mul (by positivity) (by positivity), log_mul hB.ne' hd.ne', log_rpow hs] at h₄
  have h₅ : log S ≤ c + r * log (1 + D) := by
    have he' := mul_le_mul_of_nonneg_left h₄ he.le
    have hm := congrArg (fun a : ℝ => a * log S) hep
    unfold c r
    linarith only [h₃, he', hm]
  rw [add_mul]
  apply add_le_add
  · apply (log_le_log_iff hu (by positivity)).mp
    rw [log_mul (by positivity) (by positivity), log_exp, log_rpow hd]
    unfold q
    linarith only [h₄, mul_le_mul_of_nonneg_left h₅ hp.le, mul_nonneg hr.le hl]
  · apply (log_le_log_iff hs (by positivity)).mp
    rw [log_mul (by positivity) (by positivity), log_exp, log_rpow hd]
    unfold q
    linarith only [h₅, mul_nonneg (by positivity : 0 ≤ 1 + p * r) hl]

/-- Data on the metric universal cover. The bracket `b x y` is on the
unstable leaf of `x` and stable leaf of `y`. The intrinsic distances may
have arbitrary off-leaf values. In `short_projection`, the entire
projected path stays in the stable tube after iteration. Merely checking
the two endpoints would not suffice to select the correct plaque. -/
structure LiftedProduct (X : Type*) [MetricSpace X] where
  b : X → X → X
  ds : X → X → ℝ
  du : X → X → ℝ
  diag : ∀ x, b x x = x
  rect : ∀ x y z w, b (b x y) (b z w) = b x w
  ds_zero : ∀ x, ds x x = 0
  du_zero : ∀ x, du x x = 0
  ds_nonneg : ∀ x y, 0 ≤ ds y (b x y)
  du_nonneg : ∀ x y, 0 ≤ du x (b x y)
  ds_triangle : ∀ x y z, ds z (b y z) ≤ ds z (b x z) + ds (b x z) (b y z)
  du_triangle : ∀ x y z, du z (b z y) ≤ du z (b z x) + du (b z x) (b z y)
  ds_cont : Continuous (fun p : X × X => ds p.2 (b p.1 p.2))
  du_cont : Continuous (fun p : X × X => du p.1 (b p.1 p.2))
  segments : HasSegments X
  r : ℝ
  ξ : ℝ
  θ : ℝ
  H : ℝ
  A : ℝ
  r_pos : 0 < r
  ξ_pos : 0 < ξ
  θ_pos : 0 < θ
  θ_lt : θ < 1
  H_ge : 1 ≤ H
  A_pos : 0 < A
  small : ∀ x y, dist x y ≤ ξ → ds x (b y x) ≤ r
  short_projection : ∀ (γ : I → X) (D : ℝ), Continuous γ → 0 ≤ D →
    (∀ a c : I, dist (γ a) (γ c) ≤ D * |(c : ℝ) - a|) →
    ∀ (z : X) (m : ℕ), (∀ t : I, θ ^ m * ds (γ t) (b z (γ t)) ≤ ξ) →
    ∀ a c : I, D * |(c : ℝ) - a| * H ^ m ≤ ξ →
      du (b z (γ a)) (b z (γ c)) ≤ A * θ ^ m

namespace LiftedProduct

variable {X : Type*} [MetricSpace X] (P : LiftedProduct X)

/-- The small stable side estimate (7.2). -/
def SmallTransport : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ x z v,
    P.b z x = z → P.b x v = v → P.ds x z ≤ P.r →
    P.ds v (P.b z v) ≤ K * (1 + P.du x v) ^ ε

/-- A uniform estimate along a projected stable chain, giving (7.3). -/
theorem stable_projection (h : P.SmallTransport) {ε : ℝ} (he : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ (γ : I → X) (D U : ℝ), 0 ≤ D → 1 ≤ U →
      (∀ a c : I, dist (γ a) (γ c) ≤ D * |(c : ℝ) - a|) →
      (∀ a c : I, 1 + P.du (γ a) (P.b (γ a) (γ c)) ≤ U) →
      ∀ s t : I, 1 + P.ds (γ t) (P.b (γ s) (γ t)) ≤ A * (1 + D) * U ^ ε := by
  obtain ⟨K,hK,hK'⟩ := h ε he
  have hξ := P.ξ_pos
  refine ⟨1 + (1 + 1 / P.ξ) * K, by positivity, ?_⟩
  intro γ D U hD hU hγ hbound s t
  have hu := zero_lt_one.trans_le hU
  let F := fun a : I => P.ds (γ t) (P.b (γ a) (γ t))
  have ht : F t = 0 := by simp [F, P.diag, P.ds_zero]
  have hstep (a c : I) (hac : D * |(c : ℝ) - a| * 1 ≤ P.ξ) : F c ≤ F a + K * U ^ ε := by
    rw [mul_one] at hac
    have h₁ : P.b (P.b (γ c) (γ a)) (γ a) = P.b (γ c) (γ a) := by
      simpa only [P.diag] using P.rect (γ c) (γ a) (γ a) (γ a)
    have h₂ : P.b (γ a) (P.b (γ a) (γ t)) = P.b (γ a) (γ t) := by
      simpa only [P.diag] using P.rect (γ a) (γ a) (γ a) (γ t)
    have h₃ := hK' _ _ _ h₁ h₂ (P.small _ _ ((hγ a c).trans hac))
    rw [P.rect] at h₃
    exact (P.ds_triangle (γ a) (γ c) (γ t)).trans (add_le_add le_rfl
      (h₃.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow
        (add_nonneg zero_le_one (P.du_nonneg _ _)) (hbound a t) he.le) hK.le)))
  have hF := chain_bound hD le_rfl hξ (by positivity) F t s ht hstep
  calc
    _ ≤ (1 + D) * U ^ ε + (1 + 1 / P.ξ) * (1 + D) * 1 * (K * U ^ ε) :=
      add_le_add (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hD)
        (one_le_rpow hU he.le)) hF
    _ = _ := by ring

/-- The other projection only needs short unstable chords in a plaque
and a uniform contraction time. This gives (7.4). -/
theorem unstable_projection :
    ∃ B p : ℝ, 0 < B ∧ 0 < p ∧ ∀ (γ : I → X) (D S : ℝ), Continuous γ →
      0 ≤ D → 1 ≤ S → (∀ a c : I, dist (γ a) (γ c) ≤ D * |(c : ℝ) - a|) →
      (∀ a c : I, 1 + P.ds (γ c) (P.b (γ a) (γ c)) ≤ S) →
      ∀ s t : I, 1 + P.du (γ s) (P.b (γ s) (γ t)) ≤ B * (1 + D) * S ^ p := by
  obtain ⟨C,p,hC,hp,htime⟩ := projection_time P.θ_pos P.θ_lt P.H_ge P.ξ_pos
  have hξ := P.ξ_pos
  have hA := P.A_pos
  refine ⟨1 + (1 + 1 / P.ξ) * C * P.A, p, by positivity, hp, ?_⟩
  intro γ D S hcont hD hS hγ hbound s t
  obtain ⟨m,hm,hH⟩ := htime S hS
  have hθ := P.θ_pos
  have tube (u : I) : P.θ ^ m * P.ds (γ u) (P.b (γ s) (γ u)) ≤ P.ξ :=
    (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_left zero_le_one).trans (hbound s u)) (by positivity)).trans hm
  let F := fun a : I => P.du (γ s) (P.b (γ s) (γ a))
  have hs : F s = 0 := by simp [F, P.diag, P.du_zero]
  have hstep (a c : I) (hac : D * |(c : ℝ) - a| * P.H ^ m ≤ P.ξ) : F c ≤ F a + P.A := by
    refine (P.du_triangle (γ a) (γ c) (γ s)).trans (add_le_add le_rfl
      ((P.short_projection γ D hcont hD hγ (γ s) m tube a c hac).trans ?_))
    exact mul_le_of_le_one_right hA.le (pow_le_one₀ hθ.le P.θ_lt.le)
  have hF := chain_bound hD (one_le_pow₀ P.H_ge) hξ hA.le F s t hs hstep
  calc
    _ ≤ (1 + D) * S ^ p + (1 + 1 / P.ξ) * (1 + D) * (C * S ^ p) * P.A :=
      add_le_add (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hD)
        (one_le_rpow hS hp.le)) (hF.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hH (by positivity)) hA.le))
    _ = _ := by ring

/-- Proposition 7.2. The constants are independent of the endpoints and
the choice of segment joining them. The only growth hypothesis on long
leaf segments is the one-sided small stable disk estimate (7.2). -/
theorem polynomial_global_product (h : P.SmallTransport) :
    ∃ C q : ℝ, 0 < C ∧ 0 < q ∧ ∀ x y : X,
      P.du x (P.b x y) + P.ds y (P.b x y) ≤ C * (1 + dist x y) ^ q := by
  obtain ⟨B,p,hB,hp,hU⟩ := P.unstable_projection
  let ε := (1 / 2 : ℝ) / p
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨A,hA,hS⟩ := P.stable_projection h he
  obtain ⟨C,q,hC,hq,hcross⟩ := polynomial_of_cross_bounds hA hB hp he
    (div_mul_cancel₀ _ hp.ne')
  refine ⟨C,q,hC,hq,?_⟩
  intro x y
  obtain ⟨γ,hγ,hx,hy,hspd⟩ := P.segments x y
  have speed (a c : I) : dist (γ a) (γ c) ≤ dist x y * |(c : ℝ) - a| := by
    rcases le_total a c with hac | hca
    · rw [abs_of_nonneg (sub_nonneg.mpr (show (a : ℝ) ≤ c from hac))]
      exact hspd a c hac
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (show (c : ℝ) ≤ a from hca)), dist_comm (γ a)]
      exact hspd c a hca
  let f : I × I → X × X := fun t => (γ t.1, γ t.2)
  have hf : Continuous f := (hγ.comp continuous_fst).prodMk (hγ.comp continuous_snd)
  obtain ⟨a,_,ha⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (P.ds_cont.comp hf).continuousOn
  obtain ⟨c,_,hc⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (P.du_cont.comp hf).continuousOn
  let S := 1 + P.ds (γ a.2) (P.b (γ a.1) (γ a.2))
  let U := 1 + P.du (γ c.1) (P.b (γ c.1) (γ c.2))
  have hs : 1 ≤ S := le_add_of_nonneg_right (P.ds_nonneg _ _)
  have hu : 1 ≤ U := le_add_of_nonneg_right (P.du_nonneg _ _)
  have hs' (u v : I) : 1 + P.ds (γ v) (P.b (γ u) (γ v)) ≤ S :=
    add_le_add le_rfl (ha (mem_univ (u,v)))
  have hu' (u v : I) : 1 + P.du (γ u) (P.b (γ u) (γ v)) ≤ U :=
    add_le_add le_rfl (hc (mem_univ (u,v)))
  have hsu := hS γ _ U dist_nonneg hu speed hu' a.1 a.2
  have hus := hU γ _ S hγ dist_nonneg hs speed hs' c.1 c.2
  apply le_trans _ (hcross (dist x y) S U dist_nonneg hs hu hsu hus)
  rw [← hx, ← hy]
  exact add_le_add ((le_add_of_nonneg_left zero_le_one).trans (hu' 0 1))
    ((le_add_of_nonneg_left zero_le_one).trans (hs' 0 1))

/-- A fixed-radius stable disk on the cover. -/
def disk (x : X) : Set X := {z | P.b z x = z ∧ P.ds x z ≤ P.r}

/-- Uniform chart scales for §5 in the case of empty basin complement.
There is no repeller or basin data. The inradius bound and the critical
energy data are supplied on the particular local patches in `Profile`. -/
structure CoverCharts (d : ℕ) (D : ℕ → ℝ) where
  A : ℝ
  H : ℝ
  ρ : ℝ
  c : ℝ
  tail : ℝ
  A_pos : 0 < A
  H_ge : 1 ≤ H
  ρ_pos : 0 < ρ
  c_pos : 0 < c
  c_le : c ≤ 1 / 4
  tail_pos : 0 < tail
  dim : 1 ≤ d
  lower : ∀ j, 1 ≤ D j
  upper : ∀ j, D j ≤ H ^ (2 * j)

namespace CoverCharts

variable {d : ℕ} {D : ℕ → ℝ} (G : CoverCharts d D)

/-- Radial displacement from the transported outer endpoint. For a short
chord at positive remaining arclength `t`, use the radius `c * t / D j ^ 2`
at time zero. The inradius and energy conditions are local, and a short
plaque can supply the first alternative directly. -/
def Profile (j : ℕ) (u : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, 0 < t → t ≤ G.tail / G.H ^ j → u t ≤ G.A) ∧
  ∀ t s : ℝ, 0 < t → t ≤ s → s ≤ 1 → 2 * (s - t) ≤ G.c * t / D j ^ 2 →
    u s - u t ≤ G.A ∨ ∃ a : Patch, ¬ a.covers G.ρ ∧
      EnergyData d G.A (G.A * D j ^ 2) (2 + G.A * G.H ^ (2 * j) / (G.c * t / D j ^ 2))
        G.ρ a.core a.full ∧
      ∃ x ∈ a.core, ∃ y ∈ a.core, u s - u t ≤ dist x y

/-- The uniform version of (5.4). The tail and each chord are treated
separately, so no regularity beyond the source boundary is assumed. -/
theorem diameter :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ j (u : ℝ → ℝ), G.Profile j u →
      u 1 ≤ K * (1 + (j : ℝ)) ^ (d + 1) * D j ^ (2 * d) := by
  have hA := G.A_pos
  have hc := G.c_pos
  obtain ⟨b,B,hB,hscale⟩ := local_scales G.H_ge hA hc G.tail_pos
  have hB' := zero_lt_one.trans_le hB
  let Q := G.A + G.A * G.A ^ (d - 1) * B ^ d
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hC : 1 ≤ 2 / G.c := (le_div_iff₀ hc).mpr (by linarith only [G.c_le])
  obtain ⟨K,hK,hpoly⟩ := dyadic_poly hQ hC b d G.dim
  refine ⟨K,hK,fun j u hu => ?_⟩
  obtain ⟨htail,hlog⟩ := hscale j
  have hD := G.lower j
  have hpD := zero_lt_one.trans_le hD
  have hsmall : G.A ≤ Q * (1 + (j : ℝ)) ^ d * D j ^ (2 * (d - 1)) :=
    (show G.A ≤ Q from le_add_of_nonneg_right (by positivity)).trans
      ((le_mul_of_one_le_right hQ (one_le_pow₀
        (le_add_of_nonneg_right (Nat.cast_nonneg j) : (1 : ℝ) ≤ 1 + j))).trans
          (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hD)))
  apply le_trans _ (hpoly j (D j) hD)
  apply dyadic_bound hD hC (by positivity)
  · exact (hu.1 _ (by positivity) htail).trans hsmall
  intro t s ht hts hs hstep
  have htp := lt_of_lt_of_le (by positivity) ht
  have hw : 2 * (s - t) ≤ G.c * t / D j ^ 2 := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [div_mul_eq_mul_div, ← mul_div_assoc] at hstep
    linarith only [(div_le_iff₀ hc).mp hstep]
  rw [add_comm, ← sub_le_iff_le_add]
  rcases hu.2 t s htp hts hs hw with h | ⟨a,hh,he,x,hx,y,hy,hxy⟩
  · exact h.trans hsmall
  have hv := hxy.trans (he.dist_le (fun q h => hh ⟨q,h⟩) hx hy)
  have hl := hlog _ _ hD (G.upper j) ht
  have hL := Real.log_nonneg he.scale
  apply hv.trans
  calc
    _ ≤ G.A * (G.A * D j ^ 2) ^ (d - 1) * (B * (1 + (j : ℝ))) ^ d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl _) (by positivity)
    _ = (G.A * G.A ^ (d - 1) * B ^ d) * (1 + (j : ℝ)) ^ d * D j ^ (2 * (d - 1)) := by
      rw [mul_pow G.A, mul_pow B, pow_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le) (by positivity)) (by positivity)

end CoverCharts

/-- Alternative input for (7.2). Choose an unstable segment between the
centers and assume the local radial chart data of §5 whenever all
projected tracks pull back into the short scale. Here `θ ^ j * du`
is a sufficient upper bound on the pulled-back unstable distance. -/
def SlideProfiles {d : ℕ} {D : ℕ → ℝ} (G : CoverCharts d D) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ x : X, IsCompact (P.disk x) ∧ ∀ v : X, P.b x v = v →
    ∃ γ : I → X, Continuous γ ∧ γ 0 = x ∧ γ 1 = v ∧ (∀ t, P.b x (γ t) = γ t) ∧
      (∀ a c : I, dist (γ a) (γ c) ≤ P.du x v * |(c : ℝ) - a|) ∧
      ∀ j : ℕ, (∀ z ∈ P.disk x, ∀ t : I, P.θ ^ j * P.du z (P.b z (γ t)) < η) →
        ∀ z ∈ P.disk x, ∀ t : I,
          ∃ u, G.Profile j u ∧ P.ds (γ t) (P.b z (γ t)) ≤ u 1

/-- Estimate (6.2) on the cover. This uses only local plaque contraction
on the projected track, even if that track has infinite length. -/
private theorem track_bound {γ : I → X} {L : ℝ} (hγ : Continuous γ) (hL : 0 ≤ L)
    (hspeed : ∀ a c : I, dist (γ a) (γ c) ≤ L * |(c : ℝ) - a|)
    {z : X} (hz : P.b z (γ 0) = z) {m : ℕ}
    (htube : ∀ t : I, P.θ ^ m * P.ds (γ t) (P.b z (γ t)) ≤ P.ξ)
    (j : ℕ) (t : I) :
    P.θ ^ j * P.du z (P.b z (γ t)) ≤
      ((1 + 1 / P.ξ) * P.A) * (1 + L) * P.H ^ m * P.θ ^ (m + j) := by
  let F := fun a : I => P.du z (P.b z (γ a))
  have hs : F 0 = 0 := by simp [F, hz, P.du_zero]
  have hθ := P.θ_pos
  have hA := P.A_pos
  have hstep (a c : I) (hac : L * |(c : ℝ) - a| * P.H ^ m ≤ P.ξ) :
      F c ≤ F a + P.A * P.θ ^ m :=
    (P.du_triangle (γ a) (γ c) z).trans (add_le_add le_rfl
      (P.short_projection γ L hγ hL hspeed z m htube a c hac))
  have h := chain_bound hL (one_le_pow₀ P.H_ge) P.ξ_pos (by positivity) F 0 t hs hstep
  apply (mul_le_mul_of_nonneg_left h (pow_nonneg hθ.le j)).trans
  rw [pow_add]
  exact le_of_eq (by ring)

/-- Deduction of (7.2) from a subexponential distortion envelope and
the finite-time chart profiles. Compactness supplies a maximum across
the *whole* disk and path, and one backward time works for all tracks. -/
theorem smallTransport_of_profiles {d : ℕ} {D : ℕ → ℝ} {G : CoverCharts d D}
    (h : P.SlideProfiles G) (hD : Subexp D) : P.SmallTransport := by
  intro ε he
  obtain ⟨η,hη,hdata⟩ := h
  obtain ⟨C,hC,hd⟩ := G.diameter
  have hξ := P.ξ_pos
  have hA := P.A_pos
  obtain ⟨a,b,c,htimes⟩ := short_track_times P.θ_pos P.θ_lt P.H_ge hξ hη
    (by positivity : 0 < (1 + 1 / P.ξ) * P.A)
  obtain ⟨K,hK,hgrowth⟩ := growth_bound G.lower hD d (a := a) (b := b) (c := c) hC he
  refine ⟨K,hK,?_⟩
  intro x z v hzx hxv hsmall
  have hz : z ∈ P.disk x := ⟨hzx,hsmall⟩
  have hL : 0 ≤ P.du x v := by simpa only [hxv] using P.du_nonneg x v
  obtain ⟨hcompact,hpath⟩ := hdata x
  obtain ⟨γ,hγ,hx,hv,_,hspeed,hprof⟩ := hpath v hxv
  let f : X × I → X × X := fun t => (t.1, γ t.2)
  have hf : Continuous f := continuous_fst.prodMk (hγ.comp continuous_snd)
  obtain ⟨w,hw,hmax⟩ := (hcompact.prod isCompact_univ).exists_isMaxOn
    ⟨(z,1),hz,mem_univ _⟩ (P.ds_cont.comp hf).continuousOn
  let R := 1 + P.ds (γ w.2) (P.b w.1 (γ w.2))
  have hR : 1 ≤ R := le_add_of_nonneg_right (P.ds_nonneg _ _)
  have hbound (y : X) (hy : y ∈ P.disk x) (t : I) : P.ds (γ t) (P.b y (γ t)) ≤ R :=
    (show P.ds (γ t) (P.b y (γ t)) ≤ P.ds (γ w.2) (P.b w.1 (γ w.2))
      from hmax (show (y,t) ∈ P.disk x ×ˢ (univ : Set I) from ⟨hy,mem_univ _⟩)).trans
        (le_add_of_nonneg_left zero_le_one)
  obtain ⟨m,j,hm,hj,ht⟩ := htimes _ _ hL hR
  have short (y : X) (hy : y ∈ P.disk x) (t : I) :
      P.θ ^ j * P.du y (P.b y (γ t)) < η := by
    have hy' : P.b y (γ 0) = y := by rw [hx]; exact hy.1
    have hθ := P.θ_pos
    apply lt_of_le_of_lt _ hj
    exact P.track_bound hγ hL hspeed hy' (m := m) (fun u =>
      (mul_le_mul_of_nonneg_left (hbound y hy u) (by positivity)).trans hm) j t
  obtain ⟨u,hu,hu'⟩ := hprof j short w.1 hw.1 w.2
  have hz' := hbound z hz 1
  rw [hv] at hz'
  exact hz'.trans (hgrowth _ _ j hL hR ht (add_le_add le_rfl (hu'.trans (hd _ _ hu))))

/-- The fixed-time distortion condition (1.1) now gives the polynomial
estimate, conditional on the lifted product geometry and §5 profiles. -/
theorem polynomial_of_eq11 {M E : Type} [MetricSpace M] [CompactSpace M] [Nonempty M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g : M → M} (C : Cocycle g E)
    {N d : ℕ} {G : CoverCharts d (fun j => C.envelope (N * j))}
    (h : P.SlideProfiles G) (hD : C.Equation11) :
    ∃ K q : ℝ, 0 < K ∧ 0 < q ∧ ∀ x y : X,
      P.du x (P.b x y) + P.ds y (P.b x y) ≤ K * (1 + dist x y) ^ q :=
  P.polynomial_global_product (P.smallTransport_of_profiles h ((C.subexp_of_eq11 hD).iterate N))

end LiftedProduct
end OneSided
