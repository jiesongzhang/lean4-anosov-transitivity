module

public import OneSided.JumpChords
public import OneSided.RotatedCriterion

/-!
# Local Hölder tests at the graph of the dynamics

The derivative error is tested at exact steps only. For two nearby
target charts test their transition values at the origin of the same
source. Each test may use its own constants, exponent and neighborhood
at every point of the graph. Compactness supplies uniform constants.
-/

@[expose] public section
open Filter Set Metric Function Topology
namespace OneSided.BlockCharts

private theorem holder_mono {d a b p q : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1)
    (ha : 0 ≤ a) (hab : a ≤ b) (hq : 0 < q) (hqp : q ≤ p) :
    a * d ^ p ≤ b * d ^ q :=
  mul_le_mul hab (Real.rpow_le_rpow_of_exponent_ge' hd hd' hq.le hqp)
    (Real.rpow_nonneg hd _) (ha.trans hab)

private theorem uniform_holder {X : Type} [MetricSpace X] {S : Set X} (hs : IsCompact S)
    (u v : X → ℝ) (hc : Continuous v) (hn : ∀ y, 0 ≤ v y) (hz : ∀ x ∈ S, v x = 0)
    (h : ∀ x ∈ S, ∃ K α : ℝ, 0 ≤ K ∧ 0 < α ∧
      ∀ᶠ y in 𝓝 x, u y ≤ K * v y ^ α) :
    ∃ d K α : ℝ, 0 < d ∧ 0 ≤ K ∧ 0 < α ∧
      ∀ x ∈ S, ∀ y, dist y x ≤ d → u y ≤ K * v y ^ α := by
  let T := Ici (0 : ℝ) × Ioi (0 : ℝ)
  let A (t : T) := {y : X | v y ≤ 1 ∧ u y ≤ t.1.val * v y ^ t.2.val}
  have hm (a b : T) (hab : a.1.val ≤ b.1.val) (hba : b.2.val ≤ a.2.val) :
      interior (A a) ⊆ interior (A b) := by
    apply interior_mono
    intro y hy
    exact ⟨hy.1,hy.2.trans (holder_mono (hn y) hy.1 a.1.property hab b.2.property hba)⟩
  have hdir : Directed (· ⊆ ·) (fun t => interior (A t)) := by
    intro a b
    let c : T := (⟨max a.1.val b.1.val,le_trans a.1.property (le_max_left _ _)⟩,
      ⟨min a.2.val b.2.val,lt_min a.2.property b.2.property⟩)
    exact ⟨c,hm a c (le_max_left _ _) (min_le_left _ _),
      hm b c (le_max_right _ _) (min_le_right _ _)⟩
  have hcov : S ⊆ ⋃ t, interior (A t) := by
    intro x hx
    obtain ⟨K,α,hK,ha,ht⟩ := h x hx
    refine mem_iUnion.mpr ⟨(⟨K,hK⟩,⟨α,ha⟩),mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [(hc.tendsto x).eventually_lt_const ((hz x hx).trans_lt zero_lt_one),
      ht] with y hy he
    exact ⟨hy.le,he⟩
  let : Nonempty T := ⟨(⟨0,le_refl _⟩,⟨1,zero_lt_one⟩)⟩
  obtain ⟨t,ht⟩ := hs.elim_directed_cover (fun i => interior (A i))
    (fun _ => isOpen_interior) hcov hdir
  obtain ⟨d,hd,hsub⟩ := hs.exists_cthickening_subset_open isOpen_interior ht
  exact ⟨d,t.1.val,t.2.val,hd,t.1.property,t.2.property,fun x hx y hy =>
    (show y ∈ A t from interior_subset
      (hsub (mem_cthickening_of_dist_le _ _ _ _ hx hy))).2⟩

variable {M E V : Type} [MetricSpace M] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {f : M ≃ₜ M} {B : BlockCharts f E V}
  {J : M → M → E ≃ₗᵢ[ℝ] E}

/-- Independent local estimates for two quantities on the orbit graph.
The frame identifications need not be measurable or continuous. -/
structure LocalJumps (B : BlockCharts f E V) (J : M → M → E ≃ₗᵢ[ℝ] E) : Prop where
  derivative : ∀ x : M, ∃ K α : ℝ, 0 ≤ K ∧ 0 < α ∧
    ∀ᶠ p : M × E × V in 𝓝 (x,0),
      ‖(ContinuousLinearMap.fst ℝ E V).comp (B.D p.1 (f p.1) p.2) -
        (B.stable p.1).toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ E V)‖ ≤
          K * ‖p.2‖ ^ α
  jump : ∀ x : M, ∃ K α : ℝ, 0 ≤ K ∧ 0 < α ∧
    ∀ᶠ p : M × M × M in 𝓝 (x,f x,f x),
      dist (B.ψ p.1 p.2.2 0).1 ((J p.2.1 p.2.2).symm
        (J p.2.1 p.2.1 (B.ψ p.1 p.2.1 0).1)) ≤ K * dist p.2.1 p.2.2 ^ α

namespace LocalJumps

variable [CompactSpace M] (G : B.LocalJumps J)

include G in
theorem uniform : Nonempty (B.JumpChords J) := by
  let a (x : M) : M × E × V := (x,0)
  let b (x : M) : M × M × M := (x,f x,f x)
  let u (p : M × E × V) := ‖(ContinuousLinearMap.fst ℝ E V).comp (B.D p.1 (f p.1) p.2) -
    (B.stable p.1).toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ E V)‖
  let v (p : M × M × M) := dist (B.ψ p.1 p.2.2 0).1
    ((J p.2.1 p.2.2).symm (J p.2.1 p.2.1 (B.ψ p.1 p.2.1 0).1))
  obtain ⟨r,K,α,hr,hK,ha,hd⟩ := uniform_holder
    (isCompact_range (show Continuous a from continuous_id.prodMk continuous_const)) u
    (fun p => ‖p.2‖) continuous_snd.norm (fun _ => norm_nonneg _)
    (by rintro _ ⟨x,rfl⟩; exact norm_zero) (by rintro _ ⟨x,rfl⟩; exact G.derivative x)
  obtain ⟨s,L,β,hs,hL,hb,hj⟩ := uniform_holder
    (isCompact_range (show Continuous b from
      continuous_id.prodMk (f.continuous.prodMk f.continuous))) v
    (fun p => dist p.2.1 p.2.2) (continuous_snd.fst.dist continuous_snd.snd)
    (fun _ => dist_nonneg) (by rintro _ ⟨x,rfl⟩; exact dist_self _)
    (by rintro _ ⟨x,rfl⟩; exact G.jump x)
  let d := min (min r s) (1/2)
  have hd' : 0 < d := lt_min (lt_min hr hs) (by norm_num)
  have hγ := lt_min ha hb
  refine ⟨d,max K L,min α β,hd',le_trans hK (le_max_left _ _),hγ,?_,?_⟩
  · intro x z hz
    have hm : dist (x,z) (a x) ≤ r := max_le ((dist_self _).trans_le hr.le)
      ((dist_zero_right _).trans_le (hz.trans ((min_le_left _ _).trans (min_le_left _ _))))
    have hz' : ‖z‖ ≤ 1 := (hz.trans (min_le_right _ _)).trans (by norm_num)
    exact (hd _ (mem_range_self x) _ hm).trans
      (holder_mono (norm_nonneg _) hz' hK (le_max_left _ _) hγ (min_le_left _ _))
  intro p x y hx hy
  have hd₁ : d ≤ s := (min_le_left _ _).trans (min_le_right _ _)
  have hm : dist (p,x,y) (b p) ≤ s := max_le ((dist_self _).trans_le hs.le)
    (max_le ((dist_comm _ _).trans_le (hx.le.trans hd₁))
      ((dist_comm _ _).trans_le (hy.le.trans hd₁)))
  have hxy : dist x y ≤ 1 := by
    have hd₂ : d ≤ 1/2 := min_le_right _ _
    linarith only [dist_triangle_left x y (f p),hd₂,hx,hy]
  exact (hj _ (mem_range_self p) _ hm).trans
    (holder_mono dist_nonneg hxy hL (le_max_right _ _) hγ (min_le_right _ _))

variable [FiniteDimensional ℝ E]

noncomputable def toHolderChords (G : B.LocalJumps J) : B.HolderChords J :=
  G.uniform.some.toHolderChords

include G in
theorem transitive [ConnectedSpace M] [FiniteDimensional ℝ V]
    (m : B.HorizontalMetric) (ht : B.StrictTransitions) (h : B.ZeroRate) :
    Transitive f :=
  B.transitive_of_local_charts G.toHolderChords m ht h

end LocalJumps

theorem JumpChords.localJumps (G : B.JumpChords J) : B.LocalJumps J := by
  constructor
  · intro x
    refine ⟨G.K,G.α,G.nonneg,G.positive,?_⟩
    have h := (continuous_snd.norm.tendsto (x,(0 : E × V))).eventually_lt_const
      ((norm_zero).trans_lt G.radius)
    filter_upwards [h] with p hp
    exact G.derivative _ _ hp.le
  intro x
  refine ⟨G.K,G.α,G.nonneg,G.positive,?_⟩
  have ha := f.continuous.comp (continuous_fst (X := M) (Y := M × M))
  have h₁ := (ha.dist continuous_snd.fst).tendsto (x,f x,f x)
  have h₂ := (ha.dist continuous_snd.snd).tendsto (x,f x,f x)
  have hh := (dist_self (f x)).trans_lt G.radius
  filter_upwards [h₁.eventually_lt_const hh,h₂.eventually_lt_const hh] with p hp hq
  exact G.jump _ _ _ hp hq

/-- Local jump estimates and the full chord assumptions give the
same existence criterion, even when their exponents differ. -/
theorem localJumps_iff [CompactSpace M] [FiniteDimensional ℝ E] :
    B.LocalJumps J ↔ Nonempty (B.HolderChords J) :=
  ⟨fun G => ⟨G.toHolderChords⟩,fun h => (jumpChords_iff.mpr h).some.localJumps⟩

end OneSided.BlockCharts
