module

public import OneSided.OrbitDistance
public import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
public import Mathlib.Topology.UniformSpace.Compact

/-!
# Orbit rates from a local three-time estimate

Suppose nearby points must separate by a fixed factor in at least one of
the two time directions. A pair that stays close in the future must
contract at every step: a single failure propagates forward and contradicts
boundedness. The same estimate applied to the inverse gives the other rate.
The local constants need not be fixed in advance on a compact space.
-/

@[expose] public section

open Function Set Metric Filter Topology
namespace OneSided

variable {M : Type} [MetricSpace M] {g : M ≃ₜ M}

/-- A three-time comparison for nearby points and local Lipschitz bounds.
Neither the stable classes nor any estimates on long iterates are inputs. -/
structure LocalHyperbolicity (g : M ≃ₜ M) where
  δ : ℝ
  θ : ℝ
  radius_pos : 0 < δ
  pos : 0 < θ
  lt : θ < 1
  cone : ∀ x y, dist x y ≤ δ →
    dist x y ≤ θ * max (dist (g.symm x) (g.symm y)) (dist (g x) (g y))
  lipschitz : LocallyLipschitz g
  inverse : LocallyLipschitz g.symm

namespace LocalHyperbolicity

/-- A bounded nonnegative sequence satisfying the three-time estimate
decays geometrically from its first term. -/
theorem decay {θ D : ℝ} (h₀ : 0 ≤ θ) (h₁ : θ < 1) (a : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, a n ≤ D)
    (hc : ∀ n, a (n+1) ≤ θ * max (a n) (a (n+2))) (n : ℕ) :
    a n ≤ θ ^ n * a 0 := by
  have escape (m : ℕ) : ∀ i, θ * a i < a (i+1) → a (i+1) ≤ θ ^ m * D := by
    induction m with
    | zero =>
      intro i _
      rw [pow_zero, one_mul]
      exact hb _
    | succ m ih =>
      intro i hi
      have hp := (mul_nonneg h₀ (ha i)).trans_lt hi
      have h := hc i
      rw [mul_max_of_nonneg _ _ h₀] at h
      have he := (le_max_iff.mp h).resolve_left hi.not_ge
      have hn : θ * a (i+1) < a (i+2) :=
        (mul_lt_of_lt_one_left hp h₁).trans_le
          (he.trans (mul_le_of_le_one_left (ha _) h₁.le))
      rw [pow_succ', mul_assoc]
      exact he.trans (mul_le_mul_of_nonneg_left (ih (i+1) hn) h₀)
  have step (i : ℕ) : a (i+1) ≤ θ * a i := by
    apply le_of_not_gt
    intro hi
    have ht : Tendsto (fun m : ℕ => θ ^ m * D) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h₀ h₁).mul_const D
    obtain ⟨m, hm⟩ := (ht.eventually_lt_const ((mul_nonneg h₀ (ha i)).trans_lt hi)).exists
    exact hm.not_ge (escape m i hi)
  induction n with
  | zero => rw [pow_zero, one_mul]
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    exact (step n).trans (mul_le_mul_of_nonneg_left ih h₀)

variable (D : LocalHyperbolicity g)

/-- Time reversal preserves the same constants. -/
def symm : LocalHyperbolicity g.symm where
  δ := D.δ
  θ := D.θ
  radius_pos := D.radius_pos
  pos := D.pos
  lt := D.lt
  cone x y h := by rw [max_comm]; exact D.cone x y h
  lipschitz := D.inverse
  inverse := D.lipschitz

/-- No compactness is needed for the decay of a pair that stays close. -/
theorem contract_pair {x y : M} (h : y ∈ orbitCore g D.δ x) (n : ℕ) :
    dist (g^[n] y) (g^[n] x) ≤ D.θ ^ n * dist y x := by
  refine decay D.pos.le D.lt (fun i => dist (g^[i] y) (g^[i] x))
    (fun _ => dist_nonneg) h ?_ n
  intro i
  have he := D.cone _ _ (h (i+1))
  simpa only [iterate_succ_apply', g.symm_apply_apply] using he

variable [CompactSpace M]

theorem global_bound : ∃ H : ℝ, 1 ≤ H ∧ 1 ≤ H * D.θ ∧
    ∀ x y, dist (g.symm x) (g.symm y) ≤ H * dist x y := by
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    isCompact_univ D.inverse.locallyLipschitzOn
  refine ⟨max (max 1 D.θ⁻¹) (K : ℝ), (le_max_left _ _).trans (le_max_left _ _), ?_, ?_⟩
  · exact (inv_mul_cancel₀ D.pos.ne').symm.le.trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) D.pos.le)
  · intro x y
    exact ((lipschitzOnWith_univ.mp hK).dist_le_mul x y).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)

/-- Any two points in a common forward core of radius `δ/2`
are compared pairwise at scale `δ`. -/
noncomputable def forward : OrbitRates g where
  γ := D.δ / 2
  θ := D.θ
  H := D.global_bound.choose
  radius_pos := half_pos D.radius_pos
  nonneg := D.pos.le
  lt := D.lt
  H_ge := D.global_bound.choose_spec.1
  product := D.global_bound.choose_spec.2.1
  inverse := D.global_bound.choose_spec.2.2
  contract x y z hy hz n := by
    apply D.contract_pair _ n
    intro i
    exact (dist_triangle_right _ _ (g^[i] x)).trans
      ((add_le_add (hy i) (hz i)).trans_eq (add_halves D.δ))

/-- The inverse rates use precisely the same separation hypothesis. -/
noncomputable def backward : OrbitRates g.symm := D.symm.forward

/-- Chartwise estimates near the diagonal suffice. The constant may
vary with the chart. Compactness fixes both a factor and a radius. -/
theorem of_local (hf : LocallyLipschitz g) (hi : LocallyLipschitz g.symm)
    (h : ∀ x : M, ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ ∀ᶠ p : M × M in 𝓝 (x,x),
      dist p.1 p.2 ≤ θ * max (dist (g.symm p.1) (g.symm p.2)) (dist (g p.1) (g p.2))) :
    Nonempty (LocalHyperbolicity g) := by
  let ι := Ioo (0 : ℝ) 1
  have : Nonempty ι := ⟨⟨1/2,half_pos zero_lt_one,half_lt_self zero_lt_one⟩⟩
  let V (t : ι) := {p : M × M | dist p.1 p.2 ≤ t.val *
    max (dist (g.symm p.1) (g.symm p.2)) (dist (g p.1) (g p.2))}
  have mono : Monotone (fun t => interior (V t)) := by
    intro t t' htt
    apply interior_mono
    intro p hp
    exact le_trans hp (mul_le_mul_of_nonneg_right (show t.val ≤ t'.val from htt)
      (le_max_of_le_left dist_nonneg))
  have cover : diagonal M ⊆ ⋃ t, interior (V t) := by
    rintro ⟨x,y⟩ hxy
    change x = y at hxy
    subst y
    obtain ⟨t,ht₀,ht₁,ht⟩ := h x
    exact mem_iUnion.mpr ⟨⟨t,ht₀,ht₁⟩,mem_interior_iff_mem_nhds.mpr ht⟩
  obtain ⟨t,ht⟩ := isCompact_diagonal.elim_directed_cover _
    (fun _ => isOpen_interior) cover mono.directed_le
  have hu := isOpen_interior.mem_nhdsSet.mpr ht
  rw [nhdsSet_diagonal_eq_uniformity] at hu
  obtain ⟨δ,hδ,hsub⟩ := uniformity_basis_dist_le.mem_iff.mp hu
  exact ⟨⟨δ,t.val,hδ,t.property.1,t.property.2,
    fun x y hxy => interior_subset (hsub (show (x,y) ∈ _ from hxy)),hf,hi⟩⟩

end LocalHyperbolicity
end OneSided
