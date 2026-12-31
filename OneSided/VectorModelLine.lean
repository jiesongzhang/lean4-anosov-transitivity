module

public import OneSided.VectorModelRoots

/-!
# Extending a closed subgroup by one real line

If a lattice element normalizes a closed subgroup stable under square
roots, its entire real one-parameter subgroup normalizes that subgroup.
The extension is still stable under square roots and a compact set of
representatives grows by at most one unit interval.
-/

@[expose] public section
noncomputable section
namespace OneSided.LogCoordinates.GroupChart
open Function Set Subgroup Filter Topology
open scoped Pointwise

variable {G W : Type*} [Group G] [TopologicalSpace G] [NormedAddCommGroup W]
    [NormedSpace ℝ W] (P : GroupChart W G) {K : Subgroup G}

theorem flow_int (x : G) (n : ℤ) : P.flow x n = x ^ n := by
  obtain ⟨m,rfl|rfl⟩ := Int.eq_nat_or_neg n
  · simp [flow, P.exp_pow]
  · rw [Int.cast_neg, P.flow_neg]
    simp [flow, P.exp_pow]

variable [FiniteDimensional ℝ W]

def logSpace (K : Subgroup G) (r : Rooted K) (hc : IsClosed (K : Set G)) :
    Submodule ℝ W where
  carrier := P.Exp ⁻¹' K
  zero_mem' := by simp [P.zero]
  smul_mem' t v hv := by
    change P.Exp (t • v) ∈ K
    simpa only [Set.mem_preimage, flow, Homeomorph.symm_apply_apply]
      using P.flow_mem r hc (show P.Exp v ∈ K from hv) t
  add_mem' := by
    intro v w hv hw
    have h := dyadic_product _ (P.smooth.differentiable one_ne_zero _) P.id_right P.id_left v w
    apply hc.mem_of_tendsto ((P.Exp.continuous.tendsto _).comp h)
    have h' (u : W) (hu : P.Exp u ∈ K) (s : ℝ) : P.Exp (s • u) ∈ K := by
      simpa only [flow, Homeomorph.symm_apply_apply] using P.flow_mem r hc hu s
    apply Eventually.of_forall
    intro n
    apply h'
    rw [exp_law]
    exact K.mul_mem (h' _ hv _) (h' _ hw _)

variable [IsTopologicalGroup G] [Group.IsNilpotent G]

omit [FiniteDimensional ℝ W] [Group.IsNilpotent G] in
theorem normalizer_closed (hc : IsClosed (K : Set G)) :
    IsClosed (normalizer (K : Set G) : Set G) := by
  apply isClosed_of_closure_subset
  intro x hx
  apply mem_normalizer_iff.mpr
  intro y
  constructor
  · intro hy
    exact closure_minimal (t := (fun g : G => g*y*g⁻¹) ⁻¹' (K : Set G))
      (fun _ h => (mem_normalizer_iff.mp h _).mp hy)
      (hc.preimage (by fun_prop)) hx
  · intro hy
    have he : x⁻¹*(x*y*x⁻¹)*x ∈ K :=
      closure_minimal (t := (fun g : G => g⁻¹*(x*y*x⁻¹)*g) ⁻¹' (K : Set G))
        (fun _ h => (mem_normalizer_iff''.mp h _).mp hy)
        (hc.preimage (by fun_prop)) hx
    simpa [mul_assoc] using he

variable (r : Rooted K) (hc : IsClosed (K : Set G))
    {x : G} (hx : x ∈ normalizer (K : Set G))

include r hc hx in
theorem normalizes_flow (t : ℝ) : P.flow x t ∈ normalizer (K : Set G) :=
  P.flow_mem (P.rooted_normalizer r) (normalizer_closed hc) hx t

def lineJoin (r : Rooted K) (hc : IsClosed (K : Set G))
    (hx : x ∈ normalizer (K : Set G)) : Subgroup G where
  carrier := {y | ∃ k ∈ K, ∃ t, k * P.flow x t = y}
  one_mem' := ⟨1,K.one_mem,0,by simp⟩
  mul_mem' := by
    rintro _ _ ⟨a,ha,t,rfl⟩ ⟨b,hb,s,rfl⟩
    have hu := (mem_normalizer_iff.mp (P.normalizes_flow r hc hx t) _).mp hb
    exact ⟨_, K.mul_mem ha hu, t+s, by rw [P.flow_add]; group⟩
  inv_mem' := by
    rintro _ ⟨a,ha,t,rfl⟩
    have hu := (mem_normalizer_iff''.mp (P.normalizes_flow r hc hx t) _).mp (K.inv_mem ha)
    exact ⟨_,hu,-t,by rw [P.flow_neg]; group⟩

theorem le_join : K ≤ P.lineJoin r hc hx :=
  fun k hk => ⟨k,hk,0,by simp⟩

theorem flow_join (t : ℝ) : P.flow x t ∈ P.lineJoin r hc hx :=
  ⟨1,K.one_mem,t,by simp⟩

theorem mem_join : x ∈ P.lineJoin r hc hx := by simpa using P.flow_join r hc hx 1

theorem rooted_join : Rooted (P.lineJoin r hc hx) := by
  rintro y ⟨k,hk,t,h⟩
  let v := P.flow x (t/2)
  have hv : v*v=P.flow x t := by rw [← P.flow_add, add_halves]
  have hvn := P.normalizes_flow r hc hx (t/2)
  have hkn := (mem_normalizer_iff''.mp (P.normalizes_flow r hc hx t) _).mp hk
  obtain ⟨n,hn⟩ := Group.IsNilpotent.nilpotent G
  obtain ⟨a,ha,he⟩ := P.twist_square r n v
    (fun _ h' _ => (mem_normalizer_iff''.mp hvn _).mp h') _ hkn (by simp [centerStep, hn])
  rw [hv, ← mul_assoc (P.flow x t), mul_inv_cancel_left, h] at he
  rw [← P.sq_inj _ _ he]
  exact (P.lineJoin r hc hx).mul_mem (P.flow_join r hc hx _) (P.le_join r hc hx ha)

def Reps (Δ K : Subgroup G) : Prop :=
  ∃ C : Set G, IsCompact C ∧ C ⊆ K ∧ ∀ y ∈ K, ∃ d ∈ Δ, ∃ c ∈ C, d*c=y

omit [Group.IsNilpotent G] [FiniteDimensional ℝ W] in
theorem reps_closed [T1Space G] {Δ : Subgroup G} (hd : IsDiscrete (Δ : Set G))
    (h : Reps Δ K) : IsClosed (K : Set G) := by
  obtain ⟨C,hC,hs,hr⟩ := h
  have : DiscreteTopology (Δ ⊓ K : Subgroup G) :=
    isDiscrete_iff_discreteTopology.mp (hd.mono (show ((Δ ⊓ K : Subgroup G) : Set G) ⊆ Δ from
      fun _ hy => hy.1))
  have hcl : IsClosed ((Δ ⊓ K : Subgroup G) : Set G) := Subgroup.isClosed_of_discreteTopology
  suffices (K : Set G) = ((Δ ⊓ K : Subgroup G) : Set G) * C from
    this.symm ▸ hcl.mul_right_of_isCompact hC
  ext y
  rw [Set.mem_mul]
  constructor
  · intro hy
    obtain ⟨d,hd,c,hc,rfl⟩ := hr y hy
    exact ⟨d, ⟨hd,K.mul_mem_cancel_right (hs hc) |>.mp hy⟩, c,hc,rfl⟩
  · rintro ⟨d,hd,c,hc,rfl⟩
    exact K.mul_mem hd.2 (hs hc)

theorem reps_join {Δ : Subgroup G} (h : Reps Δ K) (hd : x ∈ Δ) :
    Reps Δ (P.lineJoin r hc hx) := by
  obtain ⟨C,hC,hs,hr⟩ := h
  refine ⟨C * (P.flow x '' Icc 0 1), hC.mul (isCompact_Icc.image (P.continuous_flow x)), ?_,?_⟩
  · rintro y hy
    obtain ⟨k,hk,_,⟨t,-,rfl⟩,rfl⟩ := Set.mem_mul.mp hy
    exact ⟨k,hs hk,t,rfl⟩
  · rintro _ ⟨k,hk,t,rfl⟩
    let v := P.flow x ⌊t⌋
    have hv : v ∈ Δ := by unfold v; rw [P.flow_int]; exact Δ.zpow_mem hd _
    have he := (mem_normalizer_iff''.mp (P.normalizes_flow r hc hx ⌊t⌋) _).mp hk
    obtain ⟨d,hd',c,hc',he'⟩ := hr _ he
    refine ⟨v*d,Δ.mul_mem hv hd',c * P.flow x (Int.fract t), Set.mem_mul.mpr
      ⟨c,hc',_,⟨_,⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩,rfl⟩,rfl⟩,?_⟩
    unfold v
    rw [mul_assoc, ← mul_assoc d,he',← mul_assoc,← mul_assoc,← mul_assoc,
      mul_inv_cancel,one_mul,mul_assoc,← P.flow_add,Int.floor_add_fract]

end OneSided.LogCoordinates.GroupChart
