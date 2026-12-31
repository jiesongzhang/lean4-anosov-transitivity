module

public import OneSided.SpectrumBridgeBox
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Dimension from a local topological embedding

Take distances to the images of the first n faces of an embedded
simplex. These distances give a Lipschitz map to n-space. The covering
lemma shows that its image has interior. Hausdorff dimension can now
be applied to the distance map, even though the original embedding is
merely continuous. A local homeomorphism gives equality by symmetry.
-/

@[expose] public section

open Function Set Module Metric Topology
namespace OneSided.SpectrumBridge

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The simplex of dimension n cannot embed continuously in a real
normed space of dimension less than n. -/
theorem simplex.finrank_le {n : ℕ} {f : (Fin (n+1) → ℝ) → F}
    (hc : ContinuousOn f (simplex (Fin (n+1)))) (hi : InjOn f (simplex (Fin (n+1)))) :
    n ≤ finrank ℝ F := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · exact Nat.zero_le _
  let K := simplex (Fin (n+1))
  let Z (j : Fin n) := f '' {p ∈ K | p j.castSucc = 0}
  let D (y : F) (j : Fin n) := infDist y (Z j)
  have hl : LipschitzWith 1 D := by
    apply LipschitzWith.mk_one
    intro y z
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro j
    simpa only [NNReal.coe_one,one_mul] using (lipschitz_infDist_pt (Z j)).dist_le_mul y z
  have he (p : Fin (n+1) → ℝ) (hp : p ∈ K) (j : Fin n) :
      D (f p) j = 0 ↔ p j.castSucc = 0 := by
    have hclosed : IsClosed (Z j) := ((zero_face_compact j.castSucc).image_of_continuousOn
      (hc.mono (fun _ h => h.1))).isClosed
    have hne : (Z j).Nonempty :=
      (show {p ∈ K | p j.castSucc = 0}.Nonempty from ⟨_,other_vertex j.castSucc_ne_last⟩).image _
    rw [show D (f p) j = infDist (f p) (Z j) from rfl,← hclosed.mem_iff_infDist_zero hne]
    constructor
    · rintro ⟨q,hq,heq⟩
      rw [← hi hq.1 hp heq]
      exact hq.2
    · exact fun h => ⟨p,⟨hp,h⟩,rfl⟩
  have hpos (p) (hp : p ∈ K) (hz : p (Fin.last n) = 0) : (D ∘ f) p ≠ 0 := by
    intro h
    have hh (j : Fin n) : p j.castSucc = 0 := (he p hp j).mp (congrFun h j)
    have hs := hp.2
    rw [Fin.sum_univ_castSucc,hz,Finset.sum_eq_zero (fun j _ => hh j)] at hs
    exact zero_ne_one ((zero_add _).symm.trans hs)
  have hbox := image_interior (D ∘ f) (hl.continuous.comp_continuousOn hc)
    (fun p hp j => (he p hp j).mpr) (fun _ _ _ => infDist_nonneg) hpos hn
  have hint : (interior (range D)).Nonempty :=
    hbox.mono (interior_mono (by rintro _ ⟨p,_,rfl⟩; exact ⟨f p,rfl⟩))
  have hd := hl.dimH_range_le
  rw [Real.dimH_of_nonempty_interior hint,finrank_pi,Fintype.card_fin,
    Real.dimH_univ_eq_finrank] at hd
  exact Nat.cast_le.mp hd

omit [FiniteDimensional ℝ E] in
private theorem small_simplex {n : ℕ} (e : (Fin n → ℝ) ≃L[ℝ] E)
    {x : E} {s : Set E} (h : s ∈ 𝓝 x) :
    ∃ p : (Fin (n+1) → ℝ) → E, Continuous p ∧
      MapsTo p (simplex (Fin (n+1))) s ∧ InjOn p (simplex (Fin (n+1))) := by
  let q (y : Fin n → ℝ) := x + e y
  have hc : Continuous q := continuous_const.add e.continuous
  have h₀ : q 0 = x := by simp [q]
  have hpre : q ⁻¹' s ∈ 𝓝 0 := (hc.tendsto 0) (show s ∈ 𝓝 (q 0) by rwa [h₀])
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp hpre
  let π (p : Fin (n+1) → ℝ) (j : Fin n) := (δ/2) * p j.castSucc
  have hπ : Continuous π := continuous_pi fun _ => continuous_const.mul (continuous_apply _)
  refine ⟨q ∘ π,hc.comp hπ,fun p hp => hs (show π p ∈ ball 0 δ from ?_),fun p hp u hu hpu => ?_⟩
  · rw [mem_ball,dist_zero_right]
    apply (pi_norm_lt_iff hδ).mpr
    intro j
    obtain ⟨h₀,h₁⟩ := simplex.bounds hp j.castSucc
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (half_pos hδ).le h₀)]
    exact (mul_le_of_le_one_right (half_pos hδ).le h₁).trans_lt (half_lt_self hδ)
  · have he : π p = π u := e.injective (add_left_cancel hpu)
    have hh (j : Fin n) : p j.castSucc = u j.castSucc :=
      mul_left_cancel₀ (half_pos hδ).ne' (congrFun he j)
    funext i
    induction i using Fin.lastCases with
    | cast j => exact hh j
    | last =>
      have hs := hp.2.trans hu.2.symm
      rw [Fin.sum_univ_castSucc,Fin.sum_univ_castSucc u,Finset.sum_congr rfl (fun j _ => hh j)] at hs
      exact add_left_cancel hs

/-- A continuous injection defined on any neighborhood bounds dimension. -/
theorem finrank_le_of_injOn {s : Set E} {x : E} (h : s ∈ 𝓝 x) {f : E → F}
    (hc : ContinuousOn f s) (hi : InjOn f s) : finrank ℝ E ≤ finrank ℝ F := by
  let e := (Module.finBasis ℝ E).equivFun.symm.toContinuousLinearEquiv
  obtain ⟨p,hp,hm,hp'⟩ := small_simplex e h
  exact simplex.finrank_le (hc.comp hp.continuousOn hm) (hi.comp hp' hm)

/-- Invariance of dimension for a nonempty open partial homeomorphism. -/
theorem finrank_eq_of_chart (φ : OpenPartialHomeomorph E F) {x : E} (h : x ∈ φ.source) :
    finrank ℝ E = finrank ℝ F := by
  exact le_antisymm
    (finrank_le_of_injOn (φ.open_source.mem_nhds h) φ.continuousOn φ.injOn)
    (finrank_le_of_injOn (φ.open_target.mem_nhds (φ.map_source h))
      φ.symm.continuousOn φ.symm.injOn)

end OneSided.SpectrumBridge
