module

public import OneSided.Boundary
public import SmoothDynamics.JacobianDistortion

/-!
# Rescaling from local Jacobians

At a given point of a stable segment we use two separate samples of the derivative:
one controls a path to the complement of the basin, the other controls lifting a
short path from the center. Both are compared to the same determinant at the
center. No single point has to realize both extremal speeds.
-/

@[expose] public section

namespace OneSided
namespace Charts

variable {d : ℕ} {D : ℕ → ℝ} (G : Charts d D)

/-- Uniform data for the logarithmic stable Jacobian on a fixed larger plaque.
The constants absorb the choice of connected product boxes. -/
structure Distortion where
  L : ℝ
  q : ℝ
  nonneg : 0 ≤ L
  rate : 0 ≤ q
  contracting : q < 1
  comparison : G.H * G.ρ₀ * Real.exp (L / (1 - q)) ≤ G.A

/-- The two long factors and the short germ of the holonomy. Cutoff and
change-of-variables data must work with any valid bounds for the compositions.
The lengths of the two long factors are j and j-k. -/
def Germ (n j k : ℕ) (r v : ℝ) : Prop :=
  ∃ (a : G.α) (b c e x y z : ℝ),
    G.small n a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ e ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧
    b ≤ D j ∧ c ≤ G.A ∧ e ≤ D j ∧ x ≤ G.H ^ j ∧ y ≤ G.A ∧ z ≤ G.H ^ (j - k) ∧
    (∀ K L, b * c * e ≤ K → 2 + x * y * z / r ≤ L →
      EnergyData d G.A K L G.ρ (G.patch a).core (G.patch a).full) ∧
    ∃ p ∈ (G.patch a).core, ∃ q ∈ (G.patch a).core, v ≤ dist p q

theorem Germ.chart {n j k : ℕ} {r v : ℝ} (h : G.Germ n j k r v)
    (hr : 0 < r) : G.ChartAt n j r v := by
  obtain ⟨a, b, c, e, x, y, z, ha, hb, hc, he, hx, hy, hz,
    hb', hc', he', hx', hy', hz', hcut, hpt⟩ := h
  have hA := zero_lt_one.trans_le G.A_ge
  have hD := zero_lt_one.trans_le (G.lower j)
  have hH := zero_lt_one.trans_le G.H_ge
  refine ⟨a, ha, hcut _ _ ?_ ?_, hpt⟩
  · calc
      b * c * e ≤ D j * G.A * D j := by gcongr
      _ = _ := by ring
  · have hzz := hz'.trans (pow_le_pow_right₀ G.H_ge (Nat.sub_le j k))
    apply add_le_add le_rfl
    apply div_le_div_of_nonneg_right _ hr.le
    calc
      x * y * z ≤ G.H ^ j * G.A * G.H ^ j := by gcongr
      _ = _ := by rw [two_mul, pow_add]; ring

variable {G} (B : G.Distortion)

/-- Local hypotheses at a pair of points on the same stable segment.
The numbers l and h are derivative bounds on the two comparison paths.
The radius condition for lifting is expressed at the scale of the inverse
image, before absorbing the Jacobian loss into the source radius. -/
def Distortion.step (j : ℕ) (t s v : ℝ) : Prop :=
  v ≤ G.A ∨ ∃ gap : ℕ → ℝ, gap 0 ≤ G.ρ₀ ∧
    (∀ k < j, gap (k + 1) ≤ G.H * gap k) ∧
    ∀ k ≤ j, gap k ≤ G.H * G.ρ₀ →
      ∃ J l h a b : ℝ, 0 < J ∧
        SmoothDynamics.JacobianSample k B.L B.q (D j) J l a ∧
        SmoothDynamics.JacobianSample k B.L B.q (D j) J b h ∧
        0 ≤ h ∧ t ≤ gap k * h ∧
        ∀ (n : ℕ) (r : ℝ), 0 < r → r ≤ t / 4 →
          r ≤ Real.exp (B.L / (1 - B.q)) * G.δ n * l → 2 * (s - t) ≤ r →
          (k = j → v ≤ G.A) ∧ (k < j → G.ρ₀ ≤ gap k → G.Germ n j k r v)

theorem Distortion.rescale {j : ℕ} {t s v : ℝ} (h : B.step j t s v) :
    G.Rescaling j t s v := by
  rcases h with h | ⟨gap, hi, hgap, hprobe⟩
  · exact Or.inl h
  refine Or.inr ⟨gap, hi, hgap, ?_⟩
  intro k hkj hg
  obtain ⟨J, l, w, a, b, hJ, hl, hw, hpos, ht, hlocal⟩ := hprobe k hkj hg
  have hD := G.lower j
  have hd := zero_lt_one.trans_le hD
  have hlo := (hl.compare B.nonneg B.rate B.contracting hD).1
  have hhi := (hw.compare B.nonneg B.rate B.contracting hD).2
  have hH := zero_lt_one.trans_le G.H_ge
  have hp := G.clearance_pos
  refine ⟨J, ht.trans ?_, ?_⟩
  · calc
      gap k * w ≤ G.H * G.ρ₀ * (Real.exp (B.L / (1 - B.q)) * D j * J) :=
        mul_le_mul hg hhi hpos (by positivity)
      _ = G.H * G.ρ₀ * Real.exp (B.L / (1 - B.q)) * D j * J := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right B.comparison hd.le) hJ.le
  · intro n r hr hr' hrJ hstep
    have hδ := G.delta_pos n
    have hrad : r ≤ Real.exp (B.L / (1 - B.q)) * G.δ n * l := by
      apply hrJ.trans
      calc
        _ = Real.exp (B.L / (1 - B.q)) * G.δ n * (J / (Real.exp (B.L / (1 - B.q)) * D j)) := by
          rw [← mul_div_assoc, mul_assoc (Real.exp _) (G.δ n),
            mul_div_mul_left _ _ (Real.exp_pos _).ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hlo (by positivity)
    obtain ⟨hu, hv⟩ := hlocal n r hr hr' hrad hstep
    exact ⟨hu, fun hk hfar => Germ.chart G (hv hk hfar) hr⟩

/-- The two local estimates needed on a segment. -/
def Distortion.segment (j : ℕ) (u : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, 0 < t → t ≤ G.tail / G.H ^ j → u t ≤ G.A) ∧
  (∀ t s : ℝ, 0 < t → t ≤ s → s ≤ 1 → B.step j t s (u s - u t))

theorem Distortion.profile {j : ℕ} {u : ℝ → ℝ} (h : B.segment j u) : G.Profile j u :=
  ⟨h.1, fun t s ht hts hs => B.rescale (h.2 t s ht hts hs)⟩

end Charts
end OneSided
