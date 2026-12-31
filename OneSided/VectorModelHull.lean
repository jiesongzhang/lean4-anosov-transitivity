module

public import OneSided.VectorModelLine

/-!
# The connected hull of a discrete subgroup

Build a maximal closed root-stable subgroup with compact lattice
representatives. If a lattice element is missing, the first level of
the upper central series where this happens provides a new invariant
line, contradicting maximality of the logarithmic dimension.
-/

@[expose] public section
noncomputable section
namespace OneSided.LogCoordinates.GroupChart
open Function Set Subgroup Module commutatorElement

variable {G W : Type*} [Group G] [TopologicalSpace G] [NormedAddCommGroup W]
    [NormedSpace ℝ W] (P : GroupChart W G)

theorem flow_conj (g x : G) (t : ℝ) :
    g * P.flow x t * g⁻¹ = P.flow (g*x*g⁻¹) t := by
  unfold flow
  rw [← P.exp_conjugate, map_smul]
  have he := P.exp_conjugate g (P.Exp.symm x)
  rw [Homeomorph.apply_symm_apply] at he
  rw [← he, Homeomorph.symm_apply_apply]

variable [FiniteDimensional ℝ W] [IsTopologicalGroup G] [Group.IsNilpotent G]
    {Δ K : Subgroup G} (hd : IsDiscrete (Δ : Set G))

omit [FiniteDimensional ℝ W] [TopologicalSpace G] [IsTopologicalGroup G] in
theorem next_line (h : ¬ Δ ≤ K) :
    ∃ x ∈ Δ, x ∉ K ∧ ∀ g ∈ Δ, g*x*g⁻¹*x⁻¹ ∈ K := by
  classical
  have hs : ∃ n, ∃ x ∈ Δ, x ∉ K ∧ x ∈ centerStep G n := by
    obtain ⟨n,hn⟩ := Group.IsNilpotent.nilpotent G
    obtain ⟨x,hx,hk⟩ := Set.not_subset.mp (show ¬ (Δ : Set G) ⊆ K from h)
    exact ⟨n,x,hx,hk,by simp [centerStep,hn]⟩
  obtain ⟨x,hx,hk,hc⟩ := Nat.find_spec hs
  refine ⟨x,hx,hk,fun g hg => ?_⟩
  cases he : Nat.find hs with
  | zero =>
    rw [he] at hc
    exact (hk ((Subgroup.mem_bot.mp hc).symm ▸ K.one_mem)).elim
  | succ n =>
    rw [he] at hc
    by_contra h'
    apply Nat.find_min hs (show n < Nat.find hs by omega)
    refine ⟨_,Δ.mul_mem (Δ.mul_mem (Δ.mul_mem hg hx) (Δ.inv_mem hg)) (Δ.inv_mem hx),h',?_⟩
    change ⁅g,x⁆ ∈ centerStep G n
    rw [← commutatorElement_inv]
    exact (centerStep G n).inv_mem (mem_upperCentralSeries_succ_iff.mp hc g)

def Candidate (Δ K : Subgroup G) : Prop :=
  Rooted K ∧ IsClosed (K : Set G) ∧ Reps Δ K ∧ Δ ≤ normalizer (K : Set G)

include P in
omit [FiniteDimensional ℝ W] [IsTopologicalGroup G] [Group.IsNilpotent G] in
theorem candidate_bot : Candidate Δ (⊥ : Subgroup G) := by
  have : T2Space G := P.Exp.symm.isEmbedding.t2Space
  refine ⟨fun x h => Subgroup.mem_bot.mpr (P.sq_inj x 1 ?_), ?_, ?_, ?_⟩
  · rw [one_mul]
    exact Subgroup.mem_bot.mp h
  · simp
  · refine ⟨{1},isCompact_singleton,by simp,fun y hy => ⟨1,Δ.one_mem,1,rfl,?_⟩⟩
    rw [Subgroup.mem_bot.mp hy,one_mul]
  · rw [normalizer_eq_top]
    exact le_top

include hd in
theorem candidate_join (h : Candidate Δ K) {x : G} (hx : x ∈ Δ)
    (hg : ∀ g ∈ Δ, g*x*g⁻¹*x⁻¹ ∈ K) :
    Candidate Δ (P.lineJoin h.1 h.2.1 (h.2.2.2 hx)) := by
  have : T2Space G := P.Exp.symm.isEmbedding.t2Space
  let L := P.lineJoin h.1 h.2.1 (h.2.2.2 hx)
  have hl : K ≤ L := P.le_join _ _ _
  have r : Rooted L := P.rooted_join _ _ _
  have hr : Reps Δ L := P.reps_join _ _ _ h.2.2.1 hx
  have hc : IsClosed (L : Set G) := reps_closed hd hr
  have he (g : G) (hgd : g ∈ Δ) (y : G) (hy : y ∈ L) : g*y*g⁻¹ ∈ L := by
    obtain ⟨k,hk,t,rfl⟩ := hy
    have hm : g*x*g⁻¹ ∈ L := by
      simpa using L.mul_mem (hl (hg g hgd)) (P.mem_join h.1 h.2.1 (h.2.2.2 hx))
    rw [show g*(k * P.flow x t)*g⁻¹ = (g*k*g⁻¹)*(g*P.flow x t*g⁻¹) by group,
      P.flow_conj]
    exact L.mul_mem (hl ((mem_normalizer_iff.mp (h.2.2.2 hgd) _).mp hk))
      (P.flow_mem r hc hm t)
  refine ⟨r,hc,hr,fun g hg' => mem_normalizer_iff.mpr fun y => ⟨he g hg' y,fun h' => ?_⟩⟩
  simpa [mul_assoc] using he _ (Δ.inv_mem hg') _ h'

include P hd in
theorem hull : ∃ K : Subgroup G, Rooted K ∧ IsClosed (K : Set G) ∧ Reps Δ K ∧ Δ ≤ K := by
  let d (K : Subgroup G) (h : Candidate Δ K) := finrank ℝ (P.logSpace K h.1 h.2.1)
  let S : Set ℕ := {m | ∃ K, ∃ h : Candidate Δ K, d K h = m}
  have hs : S.Nonempty := ⟨_,⊥,P.candidate_bot,rfl⟩
  have hb : BddAbove S := by
    refine ⟨finrank ℝ W,?_⟩
    rintro _ ⟨L,hL,rfl⟩
    exact (P.logSpace L hL.1 hL.2.1).finrank_le
  obtain ⟨K,hK,hmax⟩ := Nat.sSup_mem hs hb
  refine ⟨K,hK.1,hK.2.1,hK.2.2.1,?_⟩
  by_contra hh
  obtain ⟨x,hx,hx',hg⟩ := next_line hh
  let L := P.lineJoin hK.1 hK.2.1 (hK.2.2.2 hx)
  have hL : Candidate Δ L := P.candidate_join hd hK hx hg
  have hlt : P.logSpace K hK.1 hK.2.1 < P.logSpace L hL.1 hL.2.1 := by
    refine ⟨fun _ hu => P.le_join hK.1 hK.2.1 (hK.2.2.2 hx) hu, fun hle => hx' ?_⟩
    have hxL : P.Exp (P.Exp.symm x) ∈ L := by
      rw [Homeomorph.apply_symm_apply]
      exact P.mem_join _ _ _
    have hxK : P.Exp (P.Exp.symm x) ∈ K := hle (x := P.Exp.symm x) hxL
    simpa using hxK
  have hle : d L hL ≤ sSup S := le_csSup hb ⟨L,hL,rfl⟩
  rw [← hmax] at hle
  exact (Submodule.finrank_lt_finrank_of_lt hlt).not_ge hle

end OneSided.LogCoordinates.GroupChart
