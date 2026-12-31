module

public import OneSided.LeafSecants
public import OneSided.StableJacobian
public import OneSided.LeafCore
public import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Intrinsic speed bounds from one-step tangent data

Use coordinates centered at a point, normalized so their distance agrees
with the ambient chord to first order. The step of the leaf dynamics has
the given strict derivative in these coordinates. Along any finite segment
the intermediate charts agree, so the chain rule gives the actual cocycle
product. The coordinate comparisons at the endpoints cost arbitrarily
little, even though the coordinates need not vary continuously in the center.
-/

@[expose] public section

open Filter Function Metric Set Topology
namespace OneSided

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace M]

namespace LinearSpeed

/-- Apply strict differentiability to both sides of the norm comparison.
The lower speed uses the inverse of the derivative, with no differentiability
assumption on the inverse map. -/
theorem secants [Nontrivial E] {φ : E → E} {T : E ≃L[ℝ] E} {p : E}
    (hφ : HasStrictFDerivAt φ T.toContinuousLinearMap p) {a b : ℝ}
    (ha : a < lower T) (hb : upper T < b) :
    ∀ᶠ w : E × E in 𝓝 (p,p), a * dist w.1 w.2 ≤ dist (φ w.1) (φ w.2) ∧
      dist (φ w.1) (φ w.2) ≤ b * dist w.1 w.2 := by
  filter_upwards [hφ.isLittleO.def (sub_pos.mpr ha), hφ.isLittleO.def (sub_pos.mpr hb)]
    with w h₁ h₂
  have hlow := (norm_lower T (w.1-w.2)).trans
    (norm_le_insert (φ w.1 - φ w.2) (T (w.1-w.2)))
  have hup := (norm_le_insert' (φ w.1 - φ w.2) (T (w.1-w.2))).trans
    (add_le_add (T.toContinuousLinearMap.le_opNorm _) h₂)
  change ‖φ w.1 - φ w.2 - T (w.1-w.2)‖ ≤ (lower T - a) * ‖w.1-w.2‖ at h₁
  change ‖φ w.1 - φ w.2‖ ≤ upper T * ‖w.1-w.2‖ + (b - upper T) * ‖w.1-w.2‖ at hup
  rw [dist_eq_norm,dist_eq_norm]
  constructor <;> linarith only [hlow,hup,h₁]

/-- Reserve room for arbitrarily small losses in both endpoint charts. -/
private theorem slack {a b l h : ℝ} (hl : l < a) (hh : b < h) :
    ∃ t : ℝ, 1 < t ∧ l * t * t < a ∧ b * t * t < h := by
  have ht (c : ℝ) : Tendsto (fun t : ℝ => c * t * t) (𝓝[>] 1) (𝓝 c) := by
    have hu : Tendsto (fun t : ℝ => t) (𝓝[>] 1) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (hu.const_mul c).mul hu
  exact (eventually_mem_nhdsWithin.and (((ht l).eventually_lt_const hl).and
    ((ht b).eventually_lt_const hh))).exists

private theorem compare {l h t b c d e r : ℝ}
    (hl : 0 < l) (ht : 1 < t) (hb : 0 < b) (hcd : c ≤ t * d)
    (hdc : d ≤ t * c) (her : e ≤ t * r) (hre : r ≤ t * e)
    (hlow : l * t * t * d ≤ r) (hupp : r ≤ b * d) (hhigh : b * t * t < h)
    (hc : 0 ≤ c) :
    l * c ≤ e ∧ e ≤ h * c := by
  have ht₀ := zero_lt_one.trans ht
  constructor
  · apply le_of_mul_le_mul_left _ ht₀
    calc
      _ ≤ t * (l * (t * d)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hcd hl.le) ht₀.le
      _ = l * t * t * d := by ring
      _ ≤ _ := hlow.trans hre
  · calc
      _ ≤ t * r := her
      _ ≤ t * (b * (t * c)) := mul_le_mul_of_nonneg_left
        (hupp.trans (mul_le_mul_of_nonneg_left hdc hb.le)) ht₀.le
      _ = b * t * t * c := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hhigh.le hc

end LinearSpeed

variable [CompactSpace M] {f : M ≃ₜ M} {N : ℕ}

/-- Leaf coordinates only near the centers where they are used. The
normalization is in the ambient metric, before proving any bound involving
derivatives and the intrinsic path metric. The dynamics is `g = f^N`. -/
structure LeafDifferential (A : PathAtlas (power f N)) (C : Cocycle (⇑f) E) where
  coord : M → M → E
  normalized : ∀ x (z : OrbitLeaf A x) (t : ℝ), 1 < t →
    ∀ᶠ p : OrbitLeaf A x × OrbitLeaf A x in 𝓝 (z,z),
      dist p.1.pt p.2.pt ≤ t * dist (coord z.pt p.1.pt) (coord z.pt p.2.pt) ∧
      dist (coord z.pt p.1.pt) (coord z.pt p.2.pt) ≤ t * dist p.1.pt p.2.pt
  step : ∀ x (z : OrbitLeaf A x), ∃ φ : E → E,
    HasStrictFDerivAt φ (C.block N 1 z.pt).toContinuousLinearMap (coord z.pt z.pt) ∧
    ∀ᶠ w in 𝓝 z, φ (coord z.pt w.pt) =
      coord (power f N z.pt) (power f N w.pt)

namespace LeafDifferential

open LinearSpeed OrbitLeaf

variable {A : PathAtlas (power f N)} {C : Cocycle (⇑f) E}
  (D : LeafDifferential A C) {x : M}

theorem continuousAt (z : OrbitLeaf A x) :
    ContinuousAt (fun p : OrbitLeaf A x => D.coord z.pt p.pt) z := by
  obtain ⟨U,ho,hz,hu⟩ := exists_nhds_square (D.normalized x z 2 one_lt_two)
  have h : LipschitzOnWith 2 (fun p : OrbitLeaf A x => D.coord z.pt p.pt) U := by
    apply LipschitzOnWith.of_dist_le_mul
    intro p hp q hq
    have b := (hu (mk_mem_prod hp hq)).2
    simpa only [NNReal.coe_ofNat] using!
      b.trans (mul_le_mul_of_nonneg_left (p.ambient_le q) zero_le_two)
  exact h.continuousOn.continuousAt (ho.mem_nhds hz)

/-- The scalar norm bounds below concern the derivative of the full
composition, not the product of the individual norms. -/
theorem product (k : ℕ) (z : OrbitLeaf A x) :
    ∃ φ : E → E, HasStrictFDerivAt φ (C.block N k z.pt).toContinuousLinearMap (D.coord z.pt z.pt) ∧
      ∀ᶠ w in 𝓝 z, φ (D.coord z.pt w.pt) =
        D.coord ((power f N)^[k] z.pt) ((power f N)^[k] w.pt) := by
  induction k generalizing x with
  | zero =>
    refine ⟨id,?_,Eventually.of_forall (fun _ => rfl)⟩
    rw [Cocycle.block, Nat.mul_zero,segment]
    exact hasStrictFDerivAt_id _
  | succ k ih =>
    obtain ⟨a,ha,ea⟩ := D.step x z
    obtain ⟨b,hb,eb⟩ := ih (advance z)
    have ez : a (D.coord z.pt z.pt) =
        D.coord (power f N z.pt) (power f N z.pt) := ea.self_of_nhds
    rw [advance_pt, ← ez] at hb
    refine ⟨fun v => b (a v),?_,?_⟩
    · rw [C.block_succ]
      exact hb.comp _ ha
    · have ht : Tendsto (advance : OrbitLeaf A x → OrbitLeaf A (power f N x))
          (𝓝 z) (𝓝 (advance z)) := (OrbitLeaf.step A x).continuous.tendsto z
      filter_upwards [ea,ht.eventually eb] with w hw hw'
      rw [hw]
      exact hw'

variable [Nontrivial E]

include D in
/-- Secant estimates for the forward iterate, applied to the pulled-back
leaf over the actual past point. -/
theorem speeds (k : ℕ) (z : OrbitLeaf A ((power f N).symm^[k] x))
    {l h : ℝ} (hl : l < lower (C.block N k z.pt)) (hh : upper (C.block N k z.pt) < h) :
    ∃ U : Set (OrbitLeaf A ((power f N).symm^[k] x)), IsOpen U ∧ z ∈ U ∧
      ∀ p ∈ U, ∀ q ∈ U, l * dist p q ≤ dist ((back A x k).symm p) ((back A x k).symm q) ∧
        dist ((back A x k).symm p) ((back A x k).symm q) ≤ h * dist p q := by
  let F := (back A x k).symm
  let T := C.block N k z.pt
  obtain ⟨a,ha,ha'⟩ := exists_between (max_lt (lower_pos T) hl)
  have pa' : 0 < a := (le_max_left _ _).trans_lt ha
  obtain ⟨b,hb,hb'⟩ := exists_between hh
  obtain ⟨t,ht,ht₁,ht₂⟩ := LinearSpeed.slack ha' hb'
  obtain ⟨φ,hφ,hmap⟩ := D.product k z
  have hs := (D.continuousAt z).tendsto.prodMap_nhds (D.continuousAt z).tendsto
  have hd := hs.eventually (LinearSpeed.secants hφ ht₁ hb)
  have hF := (F.continuous.prodMap F.continuous).tendsto (z,z)
  have hdst := hF.eventually (D.normalized x (F z) t ht)
  have hsrc := D.normalized _ z t ht
  have hsec : ∀ᶠ p in 𝓝 (z,z),
      a * dist p.1.pt p.2.pt ≤ dist (F p.1).pt (F p.2).pt ∧
      dist (F p.1).pt (F p.2).pt ≤ h * dist p.1.pt p.2.pt := by
    filter_upwards [hsrc,hdst,hd,prod_mem_nhds hmap hmap] with w h₁ h₂ h₃ h₄
    rcases w with ⟨p,q⟩
    simp only [Prod.map_apply,F,back_symm_pt] at h₂
    have hp : φ (D.coord z.pt p.pt) =
        D.coord ((power f N)^[k] z.pt) ((power f N)^[k] p.pt) := h₄.1
    have hq : φ (D.coord z.pt q.pt) =
        D.coord ((power f N)^[k] z.pt) ((power f N)^[k] q.pt) := h₄.2
    simp only [Prod.map_apply,hp,hq] at h₃
    simp only [F,back_symm_pt]
    exact LinearSpeed.compare pa' ht ((upper_pos T).trans hb)
      h₁.1 h₁.2 h₂.1 h₂.2 h₃.1 h₃.2 ht₂ dist_nonneg
  obtain ⟨U,ho,hz,hu⟩ := intrinsic_speeds F pa' ((upper_pos T).trans hh).le hsec
  refine ⟨U,ho,hz,fun p hp q hq => ?_⟩
  have b' := hu p hp q hq
  exact ⟨(mul_le_mul_of_nonneg_right ((le_max_right _ _).trans ha.le) dist_nonneg).trans b'.1,b'.2⟩

end LeafDifferential
end OneSided
