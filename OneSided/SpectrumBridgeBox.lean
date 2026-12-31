module

public import OneSided.SpectrumBridgeSimplex

/-!
# A box in the image of a map of a simplex

Use the first n members of a closed cover to impose lower bounds
on n coordinates and the last member for all upper bounds. This
gives an interior point without invoking invariance of domain.
-/

@[expose] public section

open Function Set Metric Topology
open scoped Classical
namespace OneSided.SpectrumBridge.simplex

variable {n : ℕ}

theorem zero_face_compact (i : Fin (n+1)) :
    IsCompact {p ∈ simplex (Fin (n+1)) | p i = 0} :=
  (compact _).inter_right (isClosed_eq (continuous_apply i) continuous_const)

theorem other_vertex {i j : Fin (n+1)} (h : i ≠ j) :
    (vertex j).val ∈ {p ∈ simplex (Fin (n+1)) | p i = 0} :=
  ⟨(vertex j).property,ite_eq_right h⟩

variable (g : (Fin (n+1) → ℝ) → Fin n → ℝ)
    (hc : ContinuousOn g (simplex (Fin (n+1))))
    (hz : ∀ p ∈ simplex (Fin (n+1)), ∀ j : Fin n, p j.castSucc = 0 → g p j = 0)
    (hp : ∀ p ∈ simplex (Fin (n+1)), ∀ j : Fin n, 0 ≤ g p j)
    (hpos : ∀ p ∈ simplex (Fin (n+1)), p (Fin.last n) = 0 → g p ≠ 0)

include hc hz hp in
private theorem hits {δ : ℝ} (hδ : 0 < δ)
    (hl : ∀ p ∈ simplex (Fin (n+1)), p (Fin.last n) = 0 → δ ≤ ‖g p‖)
    (a : Fin n → ℝ) (ha : ∀ j, 0 < a j ∧ a j < δ) :
    a ∈ g '' simplex (Fin (n+1)) := by
  let K := simplex (Fin (n+1))
  let U (j : Fin n) := {p ∈ K | a j ≤ g p j}
  let V := {p ∈ K | ∀ j, g p j ≤ a j}
  let s (i : Fin (n+1)) := Fin.lastCases (motive := fun _ => Set (Fin (n+1) → ℝ)) V U i
  have h₁ (j) : s j.castSucc = U j := Fin.lastCases_castSucc j
  have h₂ : s (Fin.last n) = V := Fin.lastCases_last
  have hK : IsClosed K := (compact _).isClosed
  have hgj (j) : ContinuousOn (fun p => g p j) K :=
    (continuous_apply j).comp_continuousOn hc
  have hs (i) : IsClosed (s i) := by
    induction i using Fin.lastCases with
    | last =>
      rw [h₂]
      have he : V = K ∩ ⋂ j, {p ∈ K | g p j ≤ a j} := by
        ext p
        simp only [V,mem_ofPred_eq,mem_inter_iff,mem_iInter]
        exact ⟨fun h => ⟨h.1,fun j => ⟨h.1,h.2 j⟩⟩,fun h => ⟨h.1,fun j => (h.2 j).2⟩⟩
      rw [he]
      exact hK.inter (isClosed_iInter fun j => hK.isClosed_le (hgj j) continuousOn_const)
    | cast j =>
      rw [h₁]
      exact hK.isClosed_le continuousOn_const (hgj j)
  have hg (i) (p) (h : p ∈ s i) : p ∈ simplex (Fin (n+1)) ∧ 0 < p i := by
    induction i using Fin.lastCases with
    | last =>
      rw [h₂] at h
      refine ⟨h.1,(h.1.1 _).lt_of_ne (fun he => ?_)⟩
      exact (hl p h.1 he.symm).not_gt ((pi_norm_lt_iff hδ).mpr (fun j => by
        rw [Real.norm_eq_abs,abs_of_nonneg (hp p h.1 j)]
        exact (h.2 j).trans_lt (ha j).2))
    | cast j =>
      rw [h₁] at h
      refine ⟨h.1,(h.1.1 _).lt_of_ne (fun he => ?_)⟩
      exact (ha j).1.not_ge (h.2.trans_eq (hz p h.1 j he.symm))
  have hcover (p) (hp : p ∈ K) : ∃ i, p ∈ s i := by
    by_cases h : ∀ j, g p j ≤ a j
    · exact ⟨Fin.last n,by rw [h₂]; exact ⟨hp,h⟩⟩
    · push Not at h
      obtain ⟨j,hj⟩ := h
      exact ⟨j.castSucc,by rw [h₁]; exact ⟨hp,hj.le⟩⟩
  obtain ⟨p,ht⟩ := intersection s hs hg hcover
  have hV : p ∈ V := h₂ ▸ ht (Fin.last n)
  refine ⟨p,hV.1,funext fun j => le_antisymm (hV.2 j) ?_⟩
  exact (show p ∈ U j from (h₁ j) ▸ ht j.castSucc).2

include hc hz hp hpos in
theorem image_interior (hn : 0 < n) :
    (interior (g '' simplex (Fin (n+1)))).Nonempty := by
  let i : Fin n := ⟨0,hn⟩
  obtain ⟨p,hp',hl⟩ := (zero_face_compact (Fin.last n)).exists_isMinOn
    ⟨_,other_vertex i.castSucc_ne_last.symm⟩ (hc.norm.mono fun _ h => h.1)
  have hδ := norm_pos_iff.mpr (hpos p hp'.1 hp'.2)
  let δ := ‖g p‖
  have hb : 0 < δ/2 := half_pos hδ
  refine ⟨fun _ => δ/2,mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (ball_mem_nhds _ hb) (fun a ha => ?_))⟩
  apply hits g hc hz hp hδ (fun y hy hy' => hl ⟨hy,hy'⟩)
  intro j
  have h := (dist_pi_lt_iff hb).mp (mem_ball.mp ha) j
  change dist (a j) (δ/2) < δ/2 at h
  rw [Real.dist_eq,abs_lt] at h
  change 0 < a j ∧ a j < δ
  constructor <;> linarith

end OneSided.SpectrumBridge.simplex
