module

public import OneSided.Direct
public import OneSided.Spectral

/-!
# Mixing directly from orbit brackets

Only the definition of mixing and its descent from an iterate are used
from the spectral module. Long orbit segments can be spliced, allowing
a small displacement of the initial point. Connectedness removes all
congruence obstructions to hitting, without a cyclic decomposition.
-/

@[expose] public section

open Set Function Metric Filter

namespace OneSided

variable {M : Type} [MetricSpace M]

/-- Local returns with a common time for two nearby endpoints give
every sufficiently large time on a connected space. -/
theorem eventually_of_local_returns [PreconnectedSpace M]
    (R : ℕ → M → M → Prop)
    (join : ∀ {n m a b c}, R n a b → R m b c → R (n + m) a c)
    {r : ℝ} (hr : 0 < r)
    (returns : ∀ a b, dist a b < r → ∃ p : ℕ, 0 < p ∧ R p a a ∧ R p a b)
    (last : ∃ L, ∀ m ≥ L, ∀ b, ∃ a, R m a b) (x y : M) :
    ∀ᶠ n in atTop, R n x y := by
  have repeatReturn {a b : M} {m : ℕ} (haa : R m a a) (hab : R m a b)
      (k : ℕ) : R (m * (k + 1)) a b := by
    induction k with
    | zero => simpa using hab
    | succ k ih =>
      rw [Nat.mul_succ, Nat.add_comm]
      exact join haa ih
  obtain ⟨p,hp,hxx,_⟩ := returns x x (by simpa using hr)
  let S : Set M := {a | ∃ k : ℕ, R (p*k) x a}
  have near {a b : M} (ha : a ∈ S) (h : dist a b < r) : b ∈ S := by
    obtain ⟨k,hk⟩ := ha
    obtain ⟨m,_,haa,hab⟩ := returns a b h
    refine ⟨k + m, ?_⟩
    rw [Nat.mul_add, Nat.mul_comm p m]
    apply join hk
    simpa only [Nat.sub_add_cancel hp] using repeatReturn haa hab (p-1)
  have hc : IsClopen S := by
    constructor
    · apply isClosed_of_closure_subset
      intro a ha
      obtain ⟨b,hb,hba⟩ := Metric.mem_closure_iff.mp ha r hr
      exact near hb ((dist_comm _ _).trans_lt hba)
    · apply Metric.isOpen_iff.mpr
      intro a ha
      exact ⟨r,hr,fun b hb => near ha ((dist_comm _ _).trans_lt (mem_ball.mp hb))⟩
  have hx : x ∈ S := ⟨1, by simpa using hxx⟩
  have full := (isClopen_iff.mp hc).resolve_left (Set.Nonempty.ne_empty ⟨x,hx⟩)
  obtain ⟨L,hL⟩ := last
  have all : ∀ᶠ k : ℕ in atTop, ∀ i : Fin p, R (p*k + (L + i.val)) x y := by
    apply eventually_all.mpr
    intro i
    obtain ⟨a,ha⟩ := hL (L+i.val) (by omega) y
    have ha' : a ∈ S := by rw [full]; exact mem_univ a
    obtain ⟨k,hk⟩ := ha'
    filter_upwards [eventually_ge_atTop (k+1)] with j hj
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le hj
    rw [show j = (t+1) + k by omega, Nat.mul_add]
    exact join (join (repeatReturn hxx hxx t) hk) ha
  obtain ⟨k,hk⟩ := eventually_atTop.mp all
  filter_upwards [eventually_ge_atTop (k*p + L)] with n hn
  have hs := hk ((n-L)/p) ((Nat.le_div_iff_mul_le hp).mpr (by omega))
    ⟨(n-L)%p,Nat.mod_lt _ hp⟩
  have hq := Nat.mod_add_div (n-L) p
  exact (show p*((n-L)/p) + (L + (n-L)%p) = n by omega) ▸ hs

/-- A nonempty sequence of long orbit segments with small jumps.
The index counts the exact total elapsed time. -/
inductive Itinerary (g : M ≃ₜ M) (L : ℕ) (r : ℝ) : ℕ → M → M → Prop
  | single {n x y} (hn : L ≤ n) (a : M) (hx : dist a x < r)
      (hy : dist (g^[n] a) y < r) : Itinerary g L r n x y
  | snoc {n m x y z} (front : Itinerary g L r n x y)
      (hm : L ≤ m) (a : M) (hy : dist a y < r)
      (hz : dist (g^[m] a) z < r) : Itinerary g L r (n+m) x z

variable {g : M ≃ₜ M} {L : ℕ} {r : ℝ}

theorem Itinerary.join {n m : ℕ} {x y z : M}
    (h : Itinerary g L r n x y) (k : Itinerary g L r m y z) :
    Itinerary g L r (n+m) x z := by
  induction k with
  | single hn a ha hb => exact h.snoc hn a ha hb
  | snoc _ hm a ha hb ih => rw [← Nat.add_assoc]; exact (ih h).snoc hm a ha hb

theorem Itinerary.eventually [PreconnectedSpace M] (ht : Transitive g)
    (hL : 0 < L) (hr : 0 < r) (x y : M) : ∀ᶠ n in atTop, Itinerary g L r n x y := by
  apply eventually_of_local_returns _ Itinerary.join (half_pos hr) _ _ x y
  · intro a b h
    let U := ball a (r/2)
    obtain ⟨v,hv⟩ := g.surjective.iterate L a
    obtain ⟨m,w,hw,hw'⟩ := transitive_iff.mp ht U (g^[L] ⁻¹' U) isOpen_ball
      ⟨a,mem_ball_self (half_pos hr)⟩ (isOpen_ball.preimage (g.continuous.iterate L))
      ⟨v,by rw [mem_preimage,hv]; exact mem_ball_self (half_pos hr)⟩
    have he : dist (g^[L+m] w) a < r/2 := by rw [iterate_add_apply]; exact hw'
    have hw₀ := (mem_ball.mp hw).trans (half_lt_self hr)
    exact ⟨L+m,by omega,.single (by omega) w hw₀ (he.trans (half_lt_self hr)),
      .single (by omega) w hw₀ ((dist_triangle _ a _).trans_lt
        ((add_lt_add he h).trans_eq (add_halves r)))⟩
  · refine ⟨L, fun m hm b => ?_⟩
    obtain ⟨a,ha⟩ := g.surjective.iterate m b
    exact ⟨a,.single hm a (by simpa using hr) (by simpa [ha] using hr)⟩

namespace OrbitBrackets

variable {S : M → Type} [∀ x, MetricSpace (S x)] {o : ∀ x, S x} {incl : ∀ x, S x → M}
    (B : OrbitBrackets g S o incl)

private theorem gamma_nonneg (x : M) : 0 ≤ B.γ := by
  obtain ⟨z,hz,_⟩ := B.bracket x x (by simpa using B.ε_pos)
  exact dist_nonneg.trans (hz 0)

variable [CompactSpace M]

/-- After a splice at time n the starting point moves by at most
γ τ^n. We reserve twice that amount, so the next splice still has
enough room. This only shadows the two endpoints of the itinerary. -/
theorem trace_endpoints {δ : ℝ} (hδ : 0 < δ) (he : δ + δ ≤ B.ε) :
    ∃ L : ℕ, 0 < L ∧ ∀ {n x y}, Itinerary g L (δ/2) n x y →
      ∃ z, dist z x < δ ∧ dist (g^[n] z) y < δ := by
  obtain ⟨K,hK⟩ := B.core_decay (half_pos hδ)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one B.τ_nonneg B.τ_lt
  have small : ∀ᶠ n : ℕ in atTop, 2 * (B.τ ^ n * B.γ) < δ/2 := by
    have ht' := (ht.mul_const B.γ).const_mul (2 : ℝ)
    exact ht'.eventually_lt_const (by simpa using half_pos hδ : 2 * (0 * B.γ) < δ/2)
  obtain ⟨L,hL⟩ := eventually_atTop.mp
    (small.and ((eventually_ge_atTop (K+1)).and (ht.eventually_lt_const (by norm_num : (0:ℝ) < 1/2))))
  refine ⟨L, by have := (hL L le_rfl).2.1; omega, ?_⟩
  intro n x y h
  suffices L ≤ n ∧ ∃ z, dist z x + 2 * (B.τ ^ n * B.γ) < δ ∧ dist (g^[n] z) y < δ by
    obtain ⟨_,z,hz,hy⟩ := this
    have hp := mul_nonneg (pow_nonneg B.τ_nonneg n) (B.gamma_nonneg x)
    exact ⟨z, by linarith, hy⟩
  induction h with
  | @single n x y hn a hx hy =>
    exact ⟨hn,a,by linarith [(hL n hn).1],hy.trans (half_lt_self hδ)⟩
  | @snoc n m x y z _ hm b hb hbz ih =>
    obtain ⟨hn,a,ha,hay⟩ := ih
    have hby := hb.trans (half_lt_self hδ)
    obtain ⟨w,hw,hw'⟩ := B.bracket b (g^[n] a)
      ((dist_triangle_right _ _ y).trans_lt ((add_lt_add hby hay).trans_le he))
    refine ⟨by omega, g.symm^[n] w, ?_, ?_⟩
    · have back := (B.unstable _ _ hw' n).trans
        (mul_le_mul_of_nonneg_left (show dist w (g^[n] a) ≤ B.γ from hw' 0)
          (pow_nonneg B.τ_nonneg n))
      rw [(show LeftInverse (⇑g.symm) (⇑g) from g.left_inv).iterate n] at back
      have pn := mul_nonneg (pow_nonneg B.τ_nonneg n) (B.gamma_nonneg x)
      have shrink := mul_le_mul_of_nonneg_left (hL m hm).2.2.le pn
      rw [pow_add]
      linarith only [ha,back,shrink,dist_triangle (g.symm^[n] w) a x]
    · rw [Nat.add_comm, iterate_add_apply,
        (show LeftInverse (⇑g) (⇑g.symm) from g.right_inv).iterate n]
      have hk := (hL m hm).2.1
      have hclose := hK m (by omega) b w hw
      exact (dist_triangle _ _ _).trans_lt ((add_lt_add hclose hbz).trans_eq (add_halves δ))

/-- On a compact connected space the given brackets promote transitivity
to topological mixing. No spectral or measure data are used. -/
theorem mixing_of_transitive [PreconnectedSpace M] (B : OrbitBrackets g S o incl)
    (ht : Transitive g) : Mixing g := by
  rintro U V hu ⟨x,hx⟩ hv ⟨y,hy⟩
  obtain ⟨a,ha,hu'⟩ := Metric.isOpen_iff.mp hu _ hx
  obtain ⟨b,hb,hv'⟩ := Metric.isOpen_iff.mp hv _ hy
  let δ := min (min a b) (B.ε / 2)
  have hδ : 0 < δ := lt_min (lt_min ha hb) (half_pos B.ε_pos)
  have hd : δ + δ ≤ B.ε := by have : δ ≤ B.ε/2 := min_le_right _ _; linarith
  obtain ⟨L,hL,htrace⟩ := B.trace_endpoints hδ hd
  filter_upwards [Itinerary.eventually ht hL (half_pos hδ) x y] with n hn
  obtain ⟨z,hz,hz'⟩ := htrace hn
  exact ⟨z,hu' (mem_ball.mpr (hz.trans_le ((min_le_left _ _).trans (min_le_left _ _)))),
    hv' (mem_ball.mpr (hz'.trans_le ((min_le_left _ _).trans (min_le_right _ _))))⟩

end OrbitBrackets

variable [CompactSpace M] [ConnectedSpace M] {f : M ≃ₜ M} {N d : ℕ}

/-- The intrinsic version allows the normed fibers to vary with the point. -/
theorem mixing_of_intrinsic_zero_rate {V : M → Type} [∀ x, NormedAddCommGroup (V x)]
    [∀ x, NormedSpace ℝ (V x)] (C : FiberCocycle (⇑f) V) (hN : 0 < N)
    (leaves : LeafGeometry (power f N) d (fun j => C.envelope (N*j)))
    (h : C.Equation11) : Mixing f := by
  apply mixing_of_iterate hN
  apply leaves.W.brackets.mixing_of_transitive
  exact leaves.W.brackets.transitive_or_repeller.resolve_right
    (fun ⟨P⟩ => (no_repeller leaves ((C.subexp_of_eq11 h).iterate N)).false P)

/-- The mixing part of Theorem A conditional on the same geometric
input as the direct transitivity theorem, with a positive iterate. -/
theorem mixing_of_zero_rate {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Cocycle (⇑f) E) (hN : 0 < N)
    (leaves : LeafGeometry (power f N) (Module.finrank ℝ E) (fun j => C.envelope (N*j)))
    (h : C.Equation11) : Mixing f := by
  apply mixing_of_iterate hN
  apply leaves.W.brackets.mixing_of_transitive
  exact leaves.W.brackets.transitive_or_repeller.resolve_right
    (fun ⟨P⟩ => (no_repeller_of_eq11 C leaves h).false P)

end OneSided
