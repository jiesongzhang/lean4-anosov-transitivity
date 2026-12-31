module

public import OneSided.VectorModelRealization
public import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# Taking square roots in nilpotent extensions

A subgroup closed under square roots has a normalizer closed under
square roots. The proof solves a twisted square equation successively
along the upper central series. No choice of a Malcev basis is needed.
-/

@[expose] public section
noncomputable section
namespace OneSided.LogCoordinates.GroupChart
open Function Set Subgroup commutatorElement

variable {G W : Type*} [Group G] [TopologicalSpace G] [NormedAddCommGroup W]
    [NormedSpace ℝ W] (P : GroupChart W G)

def Rooted (K : Subgroup G) : Prop := ∀ x : G, x*x ∈ K → x ∈ K

def flow (x : G) (t : ℝ) : G := P.Exp (t • P.Exp.symm x)

@[simp] theorem flow_one (x : G) : P.flow x 1 = x := by simp [flow]
@[simp] theorem flow_zero (x : G) : P.flow x 0 = 1 := by simp [flow, P.zero]
theorem flow_add (x : G) (s t : ℝ) :
    P.flow x (s+t) = P.flow x s * P.flow x t := P.line _ _ _
theorem flow_neg (x : G) (s : ℝ) : P.flow x (-s) = (P.flow x s)⁻¹ := by
  simp [flow, P.neg]
theorem flow_half (x : G) : P.flow x (1/2) * P.flow x (1/2) = x := by
  rw [← P.flow_add, show (1:ℝ)/2+1/2 = 1 by norm_num, P.flow_one]

theorem continuous_flow (x : G) : Continuous (P.flow x) :=
  P.Exp.continuous.comp (continuous_id.smul continuous_const)

include P in
theorem sq_inj (x y : G) (h : x*x=y*y) : x=y := by
  obtain ⟨u,rfl⟩ := P.Exp.surjective x
  obtain ⟨v,rfl⟩ := P.Exp.surjective y
  rw [← P.double, ← P.double, P.Exp.injective.eq_iff, ← two_smul ℝ, ← two_smul ℝ] at h
  exact congrArg _ (smul_right_injective W (two_ne_zero : (2:ℝ) ≠ 0) h)

theorem flow_mem {K : Subgroup G} (r : Rooted K) (hc : IsClosed (K : Set G))
    {x : G} (hx : x ∈ K) (t : ℝ) : P.flow x t ∈ K := by
  let S : AddSubgroup ℝ :=
    { carrier := P.flow x ⁻¹' K
      zero_mem' := by simp [Set.mem_preimage]
      add_mem' := fun {u v} hu hv => by
        change P.flow x (u+v) ∈ K
        rw [P.flow_add]
        exact K.mul_mem hu hv
      neg_mem' := fun {u} hu => by
        change P.flow x (-u) ∈ K
        rw [P.flow_neg]
        exact K.inv_mem hu }
  have h : (1:ℝ) ∈ S := by change P.flow x 1 ∈ K; rwa [P.flow_one]
  have hd : Dense (S : Set ℝ) := by
    apply S.dense_of_no_min
    · intro he
      rw [he, AddSubgroup.mem_bot] at h
      exact one_ne_zero h
    · rintro ⟨a,⟨ha,hp⟩,hl⟩
      have he : a/2 ∈ S := by
        apply r
        rw [← P.flow_add, add_halves]
        exact ha
      exact (half_lt_self hp).not_ge (hl ⟨he,half_pos hp⟩)
  have hclosed : IsClosed (S : Set ℝ) := hc.preimage (P.continuous_flow x)
  change t ∈ (S : Set ℝ)
  rw [← hclosed.closure_eq]
  exact hd t

variable [FiniteDimensional ℝ W] {K : Subgroup G} (r : Rooted K)

include P r in
theorem twist_square (n : ℕ) (x : G)
    (hn : ∀ y ∈ K, y ∈ centerStep G n → x⁻¹*y*x ∈ K)
    (z : G) (hz : z ∈ K) (hc : z ∈ centerStep G n) :
    ∃ a ∈ K, (x*a)*(x*a) = x*x*z := by
  induction n generalizing x z with
  | zero =>
    rw [Subgroup.mem_bot.mp hc]
    exact ⟨1,K.one_mem,by group⟩
  | succ n ih =>
    let v := P.flow z (1/2)
    have hv : v*v=z := P.flow_half z
    have hvK : v ∈ K := r _ (hv.symm ▸ hz)
    have hvC : v ∈ centerStep G (n+1) := by
      unfold v flow
      rw [P.mem_centerStep]
      exact (P.centralSpace _).smul_mem _ ((P.mem_centerStep _ _).mp (by simpa using hc))
    let u := (x⁻¹*v*x*v)⁻¹*z
    have hu : u ∈ K := K.mul_mem (K.inv_mem (K.mul_mem (hn v hvK hvC) hvK)) hz
    have huC : u ∈ centerStep G n := by
      apply (QuotientGroup.eq_one_iff _).mp
      have he : cp G n (x⁻¹*v*x) = cp G n v := by
        rw [map_mul, map_mul, map_inv, mul_assoc, (cp_central.mp hvC x).eq, inv_mul_cancel_left]
      change cp G n u = 1
      rw [show u = _ from rfl, map_mul, map_inv, map_mul, he, ← map_mul, hv, inv_mul_cancel]
    have hn' (y : G) (hy : y ∈ K) (hc' : y ∈ centerStep G n) : (x*v)⁻¹*y*(x*v) ∈ K := by
      rw [show (x*v)⁻¹*y*(x*v) = v⁻¹*(x⁻¹*y*x)*v by group]
      exact K.mul_mem (K.mul_mem (K.inv_mem hvK)
        (hn y hy (upperCentralSeries_mono G (Nat.le_succ _) hc'))) hvK
    obtain ⟨a,ha,he⟩ := ih _ hn' _ hu huC
    refine ⟨v*a,K.mul_mem hvK ha,?_⟩
    rw [← mul_assoc x v a, he]
    unfold u
    group

variable [Group.IsNilpotent G]

include P r in
theorem square_normalizes (x : G) (h : x*x ∈ normalizer (K : Set G))
    (y : G) (hy : y ∈ K) : x⁻¹*y*x ∈ K := by
  obtain ⟨k,hk⟩ := Group.IsNilpotent.nilpotent G
  have hcy : y ∈ centerStep G k := by simp [centerStep,hk]
  clear hk
  induction k generalizing y with
  | zero => rw [Subgroup.mem_bot.mp hcy]; simp
  | succ k ih =>
    let z := (x*x)⁻¹*y⁻¹*(x*x)*y
    have hz : z ∈ K := K.mul_mem ((mem_normalizer_iff''.mp h _).mp (K.inv_mem hy)) hy
    have hzc : z ∈ centerStep G k := by
      have h1 := mem_upperCentralSeries_succ_iff.mp ((centerStep G _).inv_mem hcy) (x*x)⁻¹
      apply (centerStep G _).inv_mem_iff.mp
      convert h1 using 1
      unfold z
      rw [commutatorElement_def]
      group
    obtain ⟨a,ha,he⟩ := P.twist_square r k x ih z hz hzc
    have he' : x*a = y⁻¹*x*y := P.sq_inj _ _ (he.trans (by unfold z; group))
    have h' : x⁻¹*y*x = y*a⁻¹ := by
      rw [show a = x⁻¹*(y⁻¹*x*y) by rw [← he', inv_mul_cancel_left]]
      group
    rw [h']
    exact K.mul_mem hy (K.inv_mem ha)

include P r in
theorem rooted_normalizer : Rooted (normalizer (K : Set G)) := by
  intro x h
  apply mem_normalizer_iff''.mpr
  intro y
  refine ⟨P.square_normalizes r x h y, fun hy => ?_⟩
  have h' : x⁻¹*x⁻¹ ∈ normalizer (K : Set G) := by
    rw [← mul_inv_rev]
    exact (normalizer _).inv_mem h
  simpa [mul_assoc] using P.square_normalizes r x⁻¹ h' _ hy

end OneSided.LogCoordinates.GroupChart
