module

public import OneSided.CrossCharts
public import OneSided.CrossSequence
public import OneSided.Energy

/-!
# Stable disks in a sequence of moving charts

Solve the forward cross equations with the initial horizontal coordinate
prescribed. Comparison controls the entire lifted orbit. A nearby point
of an orbit core lifts at every time, so uniqueness puts it on this graph.
Interpolating the initial horizontal coordinate gives a short arc inside
the original core. The chart image need not lie inside the core.
-/

@[expose] public section
open Function Metric unitInterval
open scoped NNReal
namespace OneSided

variable {S U M : Type} [MetricSpace S] [MetricSpace U] [MetricSpace M] {g : M ≃ₜ M}

theorem HasSegments.arc (h : HasSegments S) (u v : S) :
    ∃ c : I → S, c 0 = u ∧ c 1 = v ∧
      ∀ s t, dist (c s) (c t) ≤ dist u v * dist s t := by
  obtain ⟨c,_,h₀,h₁,hc⟩ := h u v
  refine ⟨c,h₀,h₁,fun s t => ?_⟩
  rw [Subtype.dist_eq, Real.dist_eq]
  rcases le_total s t with hst | hts
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (show s.val ≤ t.val from hst))]
    exact hc s t hst
  · rw [dist_comm (c s), abs_of_nonneg (sub_nonneg.mpr (show t.val ≤ s.val from hts))]
    exact hc t s hts

namespace CrossCharts

variable (C : CrossCharts g S U)

/-- The forward orbit stays inside the moving boxes, in the indicated coordinates. -/
def Follows (x : M) (p : ℕ → S × U) : Prop :=
  ∀ n : ℕ, g (C.φ (g^[n] x) (p n)) = C.φ (g^[n+1] x) (p (n+1))

theorem follows_center (x : M) : C.Follows x (fun _ => C.o) := by
  intro n
  rw [C.center, C.center, iterate_succ_apply']

theorem follows_image {x : M} {p : ℕ → S × U} (hp : C.Follows x p) (n : ℕ) :
    g^[n] (C.φ x (p 0)) = C.φ (g^[n] x) (p n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', ih, hp n]

/-- The local stable graph contains the part of the orbit core near the center. -/
theorem lift_core (R : OrbitRates g) {x y : M} (hy : y ∈ orbitCore g R.γ x)
    (hd : dist x y < C.ρ) :
    ∃ p, C.Follows x p ∧ C.φ x (p 0) = y ∧ dist C.o (p 0) ≤ C.B * dist x y := by
  have near (n : ℕ) : dist (g^[n] x) (g^[n] y) < C.ρ :=
    (R.contract x x y (fun _ => by rw [dist_self]; exact R.radius_pos.le) hy n).trans_lt
      ((mul_le_of_le_one_left dist_nonneg (pow_le_one₀ R.nonneg R.lt.le)).trans_lt hd)
  choose p hp hb using fun n => C.lift _ _ (near n)
  refine ⟨p,?_,hp 0,hb 0⟩
  intro n
  rw [hp,hp,iterate_succ_apply' g n y]

variable [BoundedSpace S] [BoundedSpace U] [CompleteSpace S] [CompleteSpace U]

/-- A graph over the entire horizontal disk for an arbitrary moving orbit.
Projection to the first coordinate is an isometry on initial lifted points. -/
theorem forward_graph (x : M) :
    ∃ P : S → ℕ → S × U, (∀ s, (P s 0).1 = s) ∧ (∀ s, C.Follows x (P s)) ∧
      (∀ p, C.Follows x p → P (p 0).1 = p) ∧
      (∀ s t n, dist (P s n) (P t n) ≤ (C.q : ℝ)^n * dist s t) ∧
      LipschitzWith C.q (fun s => (P s 0).2) := by
  let : Nonempty U := ⟨C.o.2⟩
  have small (n : ℕ) : dist (g (g^[n] x)) (g^[n+1] x) < C.ρ := by
    rw [iterate_succ_apply', dist_self]
    exact C.pos
  choose F hF he using fun n => C.step _ _ (small n)
  choose P hP hsol using cross_half F C.lt hF
  have hcomp (s t : S) (n : ℕ) : dist (P s n) (P t n) ≤ (C.q : ℝ)^n * dist s t := by
    simpa only [hP] using cross_compare_pow F C.lt hF (P s) (P t) (hsol s) (hsol t) n
  refine ⟨P,hP,fun s n => (he n _ _).mpr (hsol s n),?_,hcomp,?_⟩
  · intro p hp
    funext n
    apply eq_of_dist_eq_zero
    have h := cross_compare F C.lt hF (P (p 0).1) p (hsol _) (fun k => (he k _ _).mp (hp k)) n
    rw [hP, dist_self] at h
    exact h.antisymm dist_nonneg
  apply LipschitzWith.of_dist_le_mul
  intro s t
  have h := hF 0 |>.dist_le_mul ((P s 0).1, (P s 1).2) ((P t 0).1, (P t 1).2)
  rw [hsol s 0, hsol t 0] at h
  apply (max_le_iff.mp h).2.trans
  apply mul_le_mul_of_nonneg_left _ C.q.coe_nonneg
  rw [Prod.dist_eq, hP, hP]
  exact max_le le_rfl (max_le_iff.mp (cross_compare F C.lt hF (P s) (P t)
    (hsol s) (hsol t) 1 |>.trans_eq (by rw [hP, hP]))).2

/-- A plaque with the original ambient metric and quantitative tracking.
The image contains all nearby points of every forward core. -/
theorem stable_disk (x : M) :
    ∃ ψ : S → M, ψ C.o.1 = x ∧
      (∀ s t (n : ℕ), dist (g^[n] (ψ s)) (g^[n] (ψ t)) ≤
        C.A * ((C.q : ℝ)^n * dist s t)) ∧
      ∀ (R : OrbitRates g) y, y ∈ orbitCore g R.γ x → dist x y < C.ρ →
        ∃ t, ψ t = y ∧ dist C.o.1 t ≤ C.B * dist x y := by
  obtain ⟨P,_,hf,hu,hp,_⟩ := C.forward_graph x
  refine ⟨fun s => C.φ x (P s 0), ?_, ?_, ?_⟩
  · have h : P C.o.1 = fun _ => C.o := hu _ (C.follows_center x)
    dsimp only; rw [h, C.center]
  · intro s t n
    rw [C.follows_image (hf s), C.follows_image (hf t)]
    exact (C.chart _ _ _).trans (mul_le_mul_of_nonneg_left (hp s t n) C.posA.le)
  · intro R y hy hd
    obtain ⟨p,hp',he,hb⟩ := C.lift_core R hy hd
    exact ⟨(p 0).1,by dsimp only; rw [hu p hp',he],(max_le_iff.mp hb).1⟩

/-- The interpolation stays in the core even if only the two endpoints
were assumed to be there. -/
theorem arcs (R : OrbitRates g) (seg : HasSegments S) :
    CoreArcs g R.γ (min C.ρ (R.γ / (C.A * C.B))) (C.A * C.B) := by
  intro x y hy hd
  obtain ⟨ψ,hx,hψ,hl⟩ := C.stable_disk x
  obtain ⟨t,ht,hb⟩ := hl R y hy (lt_min_iff.mp hd).1
  obtain ⟨c,h₀,h₁,hc⟩ := seg.arc C.o.1 t
  refine ⟨fun s => ψ (c s), by dsimp only; rw [h₀,hx], by dsimp only; rw [h₁,ht], ?_, ?_⟩
  · intro s n
    have hs : dist s (0 : I) ≤ 1 := by
      change dist (s : ℝ) 0 ≤ 1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg s.2.1]
      exact s.2.2
    have hdist := (hc s 0).trans ((mul_le_of_le_one_right dist_nonneg hs).trans hb)
    rw [h₀] at hdist
    have h := hψ (c s) C.o.1 n
    rw [hx] at h
    apply h.trans
    apply (mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left dist_nonneg (pow_le_one₀ C.q.coe_nonneg
        (NNReal.coe_lt_one.mpr C.lt).le)).trans hdist) C.posA.le).trans
    rw [← mul_assoc, mul_comm]
    exact ((lt_div_iff₀ (mul_pos C.posA C.posB)).mp (lt_min_iff.mp hd).2).le
  · intro s u
    have h := hψ (c s) (c u) 0
    rw [pow_zero, one_mul] at h
    apply h.trans
    rw [mul_assoc C.A C.B, mul_assoc C.A]
    exact mul_le_mul_of_nonneg_left ((hc s u).trans
      (mul_le_mul_of_nonneg_right hb dist_nonneg)) C.posA.le

/-- The atlas comes from the actual nonautonomous graph over each orbit. -/
noncomputable def atlas (R : OrbitRates g) (seg : HasSegments S) : PathAtlas g where
  toOrbitRates := R
  δ := min C.ρ (R.γ / (C.A * C.B))
  C := C.A * C.B
  small_pos := lt_min C.pos (div_pos R.radius_pos (mul_pos C.posA C.posB))
  C_pos := mul_pos C.posA C.posB
  arcs := C.arcs R seg

end CrossCharts
end OneSided
