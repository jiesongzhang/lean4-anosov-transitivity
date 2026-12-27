module

public import OneSided.Volume
public import OneSided.Energy
public import OneSided.LocalScale
public import OneSided.Dyadic
public import Mathlib.Tactic.GCongr

/-!
# Uniform control up to the boundary of a basin

A local chart is supplied for a rescaled source disk at each eligible time.
No global radius or diameter estimate is required. We select the time, the
radius lost in rescaling, the number of annuli, and the subdivision ourselves.
-/

@[expose] public section

namespace OneSided

open Metric

/-- The target of a local map, with its own intrinsic metric. -/
structure Patch where
  Y : Type
  [metric : MetricSpace Y]
  core : Set Y
  full : Set Y

attribute [instance] Patch.metric

def Patch.covers (p : Patch) (ρ : ℝ) : Prop := ∃ q, ball q ρ ⊆ p.full

/-- The constants here are uniform over disks, prefixes, and backward times.
The scale indexed by n is the admissible source scale for a given compact
part of the basin. Its numerical value may shrink with n. -/
structure Charts (d : ℕ) (D : ℕ → ℝ) where
  α : Type
  patch : α → Patch
  small : ℕ → α → Prop
  ρ : ℝ
  radius_pos : 0 < ρ
  volume : BackwardVolume α small (fun a => (patch a).covers ρ)
  H : ℝ
  A : ℝ
  H_ge : 1 ≤ H
  A_ge : 1 ≤ A
  dim : 1 ≤ d
  lower : ∀ j, 1 ≤ D j
  upper : ∀ j, D j ≤ H ^ (2 * j)
  ρ₀ : ℝ
  clearance_pos : 0 < ρ₀
  δ : ℕ → ℝ
  delta_pos : ∀ n, 0 < δ n
  tail : ℝ
  tail_pos : 0 < tail

namespace Charts

variable {d : ℕ} {D : ℕ → ℝ} (G : Charts d D)

/-- Chart input for two points after moving back k iterates. The comparison
of the chord with the rescaled chord uses contraction on going forward.
The two bounds in the energy data represent the distortion of the local
composition and the norm of its inverse derivative divided by r. -/
def ChartAt (n j : ℕ) (r v : ℝ) : Prop :=
  ∃ a, G.small n a ∧
    EnergyData d G.A (G.A * (D j)^2) (2 + G.A * G.H^(2*j) / r)
      G.ρ (G.patch a).core (G.patch a).full ∧
    ∃ x ∈ (G.patch a).core, ∃ y ∈ (G.patch a).core, v ≤ dist x y

/-- Local geometric inputs at remaining arclength t. The gap is the distance
to the complementary set measured at successive inverse iterates. J denotes
the geometric mean of the singular values. Only two local radius comparisons
and the short-plaque or local chart alternatives are used. -/
def Rescaling (j : ℕ) (t s v : ℝ) : Prop :=
  v ≤ G.A ∨ ∃ gap : ℕ → ℝ, gap 0 ≤ G.ρ₀ ∧
    (∀ k < j, gap (k + 1) ≤ G.H * gap k) ∧
    ∀ k ≤ j, gap k ≤ G.H * G.ρ₀ →
      ∃ J : ℝ, t ≤ G.A * D j * J ∧
        ∀ (n : ℕ) (r : ℝ), 0 < r → r ≤ t / 4 → r ≤ G.δ n * J / D j →
          2 * (s - t) ≤ r →
          (k = j → v ≤ G.A) ∧ (k < j → G.ρ₀ ≤ gap k → G.ChartAt n j r v)

/-- A stable segment is parametrized by remaining arclength and held
constant beyond its length (at most one). The real function is displacement
from the transported outer endpoint. -/
def Profile (j : ℕ) (u : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, 0 < t → t ≤ G.tail / G.H ^ j → u t ≤ G.A) ∧
  (∀ t s : ℝ, 0 < t → t ≤ s → s ≤ 1 → G.Rescaling j t s (u s - u t))

/-- First crossing capped by the time at which all tracks have become short. -/
theorem first_crossing {gap : ℕ → ℝ} {j : ℕ} (hi : gap 0 ≤ G.ρ₀)
    (hs : ∀ k < j, gap (k + 1) ≤ G.H * gap k) :
    ∃ k ≤ j, gap k ≤ G.H * G.ρ₀ ∧ (k = j ∨ G.ρ₀ ≤ gap k) := by
  classical
  have hex : ∃ k : ℕ, k = j ∨ G.ρ₀ ≤ gap k := ⟨j, Or.inl rfl⟩
  let k := Nat.find hex
  have hkj : k ≤ j := Nat.find_min' hex (Or.inl rfl)
  refine ⟨k, hkj, ?_, Nat.find_spec hex⟩
  have hH := G.H_ge
  have hr := G.clearance_pos
  cases he : k with
  | zero => exact hi.trans (le_mul_of_one_le_left hr.le hH)
  | succ l =>
    have hl : l < k := by omega
    have hlt : gap l ≤ G.ρ₀ := le_of_not_ge fun h => Nat.find_min hex hl (Or.inr h)
    exact (hs l (by omega)).trans (mul_le_mul_of_nonneg_left hlt (by linarith))

private theorem adapt {j n : ℕ} {t s v c : ℝ}
    (hc : 0 < c) (hc' : c ≤ 1 / 4)
    (hcJ : ∀ t D J : ℝ, 0 ≤ t → 1 ≤ D → t ≤ G.A * D * J →
      c * t / D ^ 2 ≤ G.δ n * J / D)
    (ht : 0 < t) (hstep : (s - t) * (2 / c * D j ^ 2) ≤ t)
    (h : G.Rescaling j t s v) :
    v ≤ G.A ∨ G.ChartAt n j (c * t / D j ^ 2) v := by
  rcases h with h | ⟨gap, hi, hs, hgeom⟩
  · exact Or.inl h
  obtain ⟨k, hkj, hgap, hstop⟩ := G.first_crossing hi hs
  obtain ⟨J, hJ, hlocal⟩ := hgeom k hkj hgap
  have hD := G.lower j
  have hpD := zero_lt_one.trans_le hD
  have hr : c * t / D j ^ 2 ≤ t / 4 := by
    apply (div_le_iff₀ (by positivity)).mpr
    calc
      c * t ≤ (1 / 4) * t := mul_le_mul_of_nonneg_right hc' ht.le
      _ = t / 4 := by ring
      _ ≤ t / 4 * D j ^ 2 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hD)
  have hw : 2 * (s - t) ≤ c * t / D j ^ 2 := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [div_mul_eq_mul_div, ← mul_div_assoc] at hstep
    linarith only [(div_le_iff₀ hc).mp hstep]
  obtain ⟨h₁, h₂⟩ := hlocal n (c * t / D j ^ 2) (by positivity) hr (hcJ _ _ _ ht.le hD hJ) hw
  rcases hkj.eq_or_lt with e | e
  · exact Or.inl (h₁ e)
  · exact Or.inr (h₂ e (hstop.resolve_left e.ne))

private theorem chord {n j : ℕ} {r v B : ℝ}
    (holes : ∀ a, G.small n a → ¬ (G.patch a).covers G.ρ)
    (hB : 1 ≤ B) (hl : 1 + Real.log (2 + G.A * G.H ^ (2 * j) / r) ≤ B * (1 + j))
    (h : v ≤ G.A ∨ G.ChartAt n j r v) :
    v ≤ (G.A + G.A * G.A ^ (d - 1) * B ^ d) * (1 + (j : ℝ)) ^ d * D j ^ (2 * (d - 1)) := by
  have hA := zero_lt_one.trans_le G.A_ge
  have hb := zero_lt_one.trans_le hB
  have hD := G.lower j
  have hp := zero_lt_one.trans_le hD
  rcases h with h | ⟨a, ha, he, x, hx, y, hy, hxy⟩
  · exact h.trans ((le_add_of_nonneg_right (by positivity :
      0 ≤ G.A * G.A ^ (d - 1) * B ^ d)).trans
        ((le_mul_of_one_le_right (by positivity) (one_le_pow₀
          (le_add_of_nonneg_right (Nat.cast_nonneg j) : (1 : ℝ) ≤ 1 + j))).trans
          (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hD))))
  · have hh : ∀ q, ¬ ball q G.ρ ⊆ (G.patch a).full :=
      fun q hq => holes a ha ⟨q, hq⟩
    have hlog := Real.log_nonneg he.scale
    have hv := hxy.trans (he.dist_le hh hx hy)
    apply hv.trans
    calc
      _ ≤ G.A * (G.A * D j ^ 2) ^ (d - 1) * (B * (1 + (j : ℝ))) ^ d :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl _) (by positivity)
      _ = (G.A * G.A ^ (d - 1) * B ^ d) * (1 + (j : ℝ)) ^ d * D j ^ (2 * (d - 1)) := by
        rw [mul_pow G.A, mul_pow B, pow_mul]
        ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_left hA.le

/-- Proposition 5.1, in the form required for the moving center. This is
uniform in the disk, the boundary distance and every prefix of a slide. -/
theorem diameter :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ j (u : ℝ → ℝ), G.Profile j u →
      u 1 ≤ K * (1 + (j : ℝ)) ^ (d + 1) * D j ^ (2 * d) := by
  obtain ⟨n, hn⟩ := G.volume.forbidden
  have hA := zero_lt_one.trans_le G.A_ge
  obtain ⟨c, hc, hc', hcJ⟩ := source_scale hA (G.delta_pos n)
  obtain ⟨b, B, hB, hscale⟩ := local_scales G.H_ge hA hc G.tail_pos
  let Q := G.A + G.A * G.A ^ (d - 1) * B ^ d
  have hpB := zero_lt_one.trans_le hB
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hC : 1 ≤ 2 / c := (le_div_iff₀ hc).mpr (by linarith)
  obtain ⟨K, hK, hpoly⟩ := dyadic_poly hQ hC b d G.dim
  refine ⟨K, hK, fun j u hu => ?_⟩
  obtain ⟨htail, hlog⟩ := hscale j
  have hD := G.lower j
  have hpD := zero_lt_one.trans_le hD
  apply le_trans _ (hpoly j (D j) hD)
  apply dyadic_bound hD hC (by positivity)
  · have ht := hu.1 _ (by positivity) htail
    have hle : G.A ≤ Q := le_add_of_nonneg_right (by positivity)
    exact ht.trans <| hle.trans <| (le_mul_of_one_le_right hQ
      (one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg j) : (1 : ℝ) ≤ 1 + j))).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hD))
  · intro t s ht hts hs hstep
    have htp := lt_of_lt_of_le (by positivity) ht
    have ha := G.adapt hc hc' hcJ htp hstep (hu.2 t s htp hts hs)
    have hv := G.chord hn hB (hlog _ _ hD (G.upper j) ht) ha
    unfold Q
    linarith only [hv]

end Charts
end OneSided
