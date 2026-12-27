module

public import OneSided.Bracket

/-!
# Inverse trapping of a stable-saturated invariant set

The bracket above a point of a stable-saturated set remains in that set.
Its backward orbit shadows the backward orbit of a nearby point uniformly.
A finite intersection of inverse-orbit conditions on shrinking neighborhoods
then gives a strict trapping neighborhood for one step.
-/

@[expose] public section

open Function Set Metric Filter Topology

namespace OneSided.OrbitBrackets

variable {M : Type} [MetricSpace M] {g : M ≃ₜ M} {S : M → Type} [∀ x, MetricSpace (S x)]
  {o : ∀ x, S x} {incl : ∀ x, S x → M}

/-- A closed, invariant, stable-saturated set is the maximal invariant set
of an inverse trapping neighborhood. No nonwandering or spectral data are used. -/
theorem core_trap (B : OrbitBrackets g S o incl) {K : Set M}
    (hc : IsClosed K) (hi : ∀ x, g x ∈ K ↔ x ∈ K)
    (hs : ∀ x ∈ K, ∀ y, Asymptotic g y x → y ∈ K)
    (hf : ∀ (x w : M), w ∈ orbitCore g B.γ x → Asymptotic g w x) :
    ∃ V : Set M, IsOpen V ∧ K ⊆ V ∧ MapsTo g.symm (closure V) V ∧
      ∀ x : M, (∀ n : ℕ, g^[n] x ∈ V) → x ∈ K := by
  have back (n : ℕ) : MapsTo (g.symm^[n]) K K := by
    intro x hx
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [iterate_succ_apply', ← hi, g.apply_symm_apply]
      exact ih
  have attracts {δ : ℝ} (hδ : 0 < δ) :
      ∀ᶠ n : ℕ in atTop, MapsTo (g.symm^[n]) (thickening B.ε K) (thickening δ K) := by
    have hlim : Tendsto (fun n : ℕ => B.τ ^ n * B.γ) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one B.τ_nonneg B.τ_lt).mul_const B.γ
    filter_upwards [hlim.eventually (gt_mem_nhds hδ)] with n hn
    intro y hy
    obtain ⟨x,hx,hxy⟩ := mem_thickening_iff.mp hy
    obtain ⟨w,hw,hu⟩ := B.bracket x y ((dist_comm _ _).trans_lt hxy)
    refine mem_thickening_iff.mpr ⟨_, back n (hs x hx w (hf x w hw)), ?_⟩
    rw [dist_comm]
    exact lt_of_le_of_lt ((B.unstable y w hu n).trans
      (mul_le_mul_of_nonneg_left (show dist w y ≤ B.γ from hu 0) (pow_nonneg B.τ_nonneg n))) hn
  have he := B.ε_pos
  obtain ⟨N,hN⟩ := eventually_atTop.mp (attracts (half_pos he))
  let r := fun i : ℕ => B.ε / 2 + B.ε / (i + 4 : ℝ)
  have lo (i : ℕ) : B.ε / 2 < r i := lt_add_of_pos_right _ (by positivity)
  have pos (i : ℕ) : 0 < r i := (half_pos he).trans (lo i)
  have step (i : ℕ) : r (i+1) < r i := by
    apply add_lt_add_right
    exact div_lt_div_of_pos_left he (by positivity) (by push_cast; linarith)
  let V := ⋂ i ∈ Finset.range (N+1), g.symm^[i] ⁻¹' thickening (r i) K
  have tube (i : ℕ) (hi' : i ≤ N) : MapsTo (g.symm^[i]) V (thickening (r i) K) :=
    fun _ hx => mem_iInter₂.mp hx i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi'))
  have bound : closure V ⊆ thickening B.ε K := by
    have h0 : r 0 < B.ε := by unfold r; push_cast; linarith
    exact ((tube 0 (Nat.zero_le N)).closure continuous_id).subset_preimage.trans
      ((closure_thickening_subset_cthickening _ _).trans
        (cthickening_subset_thickening' he h0 K))
  refine ⟨V, isOpen_biInter_finset (fun i _ =>
    isOpen_thickening.preimage (g.symm.continuous.iterate i)), ?_, ?_, ?_⟩
  · intro x hx
    exact mem_iInter₂.mpr fun i _ => self_subset_thickening (pos i) K (back i hx)
  · intro x hx
    apply mem_iInter₂.mpr
    intro i _
    change g.symm^[i] (g.symm x) ∈ thickening (r i) K
    rw [← iterate_succ_apply]
    rcases le_total (i+1) N with h | h
    · have hmem := (tube _ h).closure (g.symm.continuous.iterate (i+1)) hx
      exact cthickening_subset_thickening' (pos i) (step i) K
        (closure_thickening_subset_cthickening _ _ hmem)
    · exact thickening_mono (lo i).le K (hN _ h (bound hx))
  · intro x hx
    rw [← hc.closure_eq, closure_eq_iInter_thickening]
    apply mem_iInter₂.mpr
    intro δ hδ
    obtain ⟨n,hn⟩ := (attracts hδ).exists
    have hmem := hn (bound (subset_closure (hx n)))
    rwa [(show LeftInverse (⇑g.symm) (⇑g) from g.left_inv).iterate n x] at hmem

end OneSided.OrbitBrackets
