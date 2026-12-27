module

public import Mathlib.Dynamics.Transitive
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Trapping neighborhoods and stable boundary points

The action is the forward action of the natural numbers, including time zero.
The basin is defined using inverse iterates. No global density of periodic points
and no statement about the boundary of a repeller is assumed.
-/

@[expose] public section

namespace OneSided

open Set Function Filter Topology Metric
open scoped Pointwise

variable {M : Type*} [MetricSpace M]

/-- The additive action of forward iteration. -/
@[instance_reducible] def forward (f : M → M) : AddAction ℕ M where
  vadd n x := f^[n] x
  add_vadd := iterate_add_apply f
  zero_vadd := iterate_zero_apply f

/-- The standard Mathlib notion for the forward natural number action. -/
abbrev Transitive (f : M → M) : Prop :=
  letI := forward f
  AddAction.IsTopologicallyTransitive ℕ M

theorem transitive_iff {f : M → M} : Transitive f ↔
    ∀ U V : Set M, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
      ∃ n : ℕ, ∃ x ∈ U, f^[n] x ∈ V := by
  let := forward f
  constructor
  · intro h U V hu u hv v
    obtain ⟨n, y, ⟨x,hx,rfl⟩, hy⟩ := h.exists_vadd_inter hu u hv v
    exact ⟨n, x, hx, hy⟩
  · intro h
    constructor
    intro U V hu u hv v
    obtain ⟨n,x,hx,hy⟩ := h U V hu u hv v
    exact ⟨n, f^[n] x, ⟨x,hx,rfl⟩,hy⟩

theorem of_iterate {f : M → M} {N : ℕ} (h : Transitive f^[N]) : Transitive f := by
  rw [transitive_iff] at *
  intro U V hu u hv v
  obtain ⟨n,x,hx,hy⟩ := h U V hu u hv v
  exact ⟨N * n, x, hx, by rwa [iterate_mul]⟩

/-- Proper repeller supplied by a spectral decomposition. The last field expresses
arbitrarily late backward visits between relatively open parts of the basic set. -/
structure Repeller (g : M ≃ₜ M) where
  R : Set M
  V : Set M
  closed_R : IsClosed R
  occupied : R.Nonempty
  open_V : IsOpen V
  proper : V ≠ univ
  inside : R ⊆ V
  trapping : MapsTo g.symm (closure V) V
  invariant : ∀ x, g x ∈ R ↔ x ∈ R
  maximal : ∀ x, (∀ n : ℕ, g^[n] x ∈ V) → x ∈ R
  visits : ∀ U W : Set M, IsOpen U → IsOpen W → (U ∩ R).Nonempty →
    (W ∩ R).Nonempty → ∀ N : ℕ, ∃ n ≥ N, ∃ x ∈ U ∩ R, g.symm^[n] x ∈ W

/-- Forward and backward asymptotic relations in the ambient metric. -/
def Asymptotic (f : M → M) (x y : M) : Prop :=
  Tendsto (fun n : ℕ => dist (f^[n] x) (f^[n] y)) atTop (𝓝 0)

namespace Repeller

variable {g : M ≃ₜ M} (P : Repeller g)

def basin : Set M := ⋃ n : ℕ, g.symm^[n] ⁻¹' P.V

theorem mem_basin {z : M} : z ∈ P.basin ↔ ∃ n : ℕ, g.symm^[n] z ∈ P.V :=
  mem_iUnion

theorem open_basin : IsOpen P.basin :=
  isOpen_iUnion fun n => P.open_V.preimage (g.symm.continuous.iterate n)

theorem backward {z : M} (h : z ∈ P.R) (n : ℕ) : g.symm^[n] z ∈ P.R := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [iterate_succ_apply', ← P.invariant, g.apply_symm_apply]
    exact ih

theorem forward_mem {z : M} (h : z ∈ P.R) (n : ℕ) : g^[n] z ∈ P.R := by
  induction n with
  | zero => exact h
  | succ n ih => rwa [iterate_succ_apply', P.invariant]

theorem increasing : Monotone (fun n : ℕ => g.symm^[n] ⁻¹' P.V) := by
  apply monotone_nat_of_le_succ
  intro n x hx
  change g.symm^[n+1] x ∈ P.V
  rw [iterate_succ_apply']
  exact P.trapping (subset_closure hx)

variable [CompactSpace M]

theorem basin_proper : P.basin ≠ univ := by
  intro h
  obtain ⟨n,hn⟩ := isCompact_univ.elim_directed_cover
    (fun n : ℕ => g.symm^[n] ⁻¹' P.V)
    (fun n => P.open_V.preimage (g.symm.continuous.iterate n))
    (show univ ⊆ P.basin by rw [h]) P.increasing.directed_le
  apply P.proper
  apply eq_univ_of_forall
  intro x
  have hx : g.symm^[n] (g^[n] x) ∈ P.V := hn (mem_univ _)
  rwa [(show LeftInverse (⇑g.symm) (⇑g) from g.left_inv).iterate n x] at hx

theorem boundary [PreconnectedSpace M] : ∃ a ∈ closure P.basin, a ∉ P.basin := by
  by_contra! h
  have hc := isClosed_of_closure_subset (s := P.basin) (fun a ha => h a ha)
  rcases isClopen_iff.mp ⟨hc, P.open_basin⟩ with h0 | h1
  · obtain ⟨p,hp⟩ := P.occupied
    exact (show P.basin.Nonempty from ⟨p, P.mem_basin.mpr ⟨0,P.inside hp⟩⟩).ne_empty h0
  · exact P.basin_proper h1

theorem cushion : ∃ η : ℝ, 0 < η ∧ thickening η P.R ⊆ P.V :=
  P.closed_R.isCompact.exists_thickening_subset_open P.open_V P.inside

/-- The whole stable leaf of a point in the repeller stays in the repeller. -/
theorem stable {p z : M} (hp : p ∈ P.R) (hz : Asymptotic g z p) : z ∈ P.R := by
  obtain ⟨η,hη,hsub⟩ := P.cushion
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hz.eventually_lt_const hη)
  apply P.maximal
  intro n
  have hn : g^[N+n] z ∈ P.V := hsub (mem_thickening_iff.mpr
    ⟨_, P.forward_mem hp (N+n), hN _ (by omega)⟩)
  rw [iterate_add_apply] at hn
  have : g.symm^[N] (g^[N] (g^[n] z)) ∈ P.V :=
    P.increasing (Nat.zero_le N) (show g^[N] (g^[n] z) ∈ g.symm^[0] ⁻¹' P.V from hn)
  rwa [(show LeftInverse (⇑g.symm) (⇑g) from g.left_inv).iterate N] at this

/-- Uniform slack in the trapping condition also gives saturation of the basin. -/
theorem unstable {p z : M} (hp : p ∈ P.basin) (hz : Asymptotic g.symm z p) :
    z ∈ P.basin := by
  obtain ⟨η,hη,hsub⟩ := (isClosed_closure (s := P.V)).isCompact.exists_thickening_subset_open
    (P.open_V.preimage g.symm.continuous) P.trapping
  obtain ⟨N,hN⟩ := P.mem_basin.mp hp
  obtain ⟨n, hn, hdist⟩ := ((eventually_ge_atTop N).and (hz.eventually_lt_const hη)).exists
  have hn' : g.symm^[n] p ∈ P.V := P.increasing hn hN
  refine P.mem_basin.mpr ⟨n+1, ?_⟩
  rw [iterate_succ_apply']
  exact hsub (mem_thickening_iff.mpr ⟨_,subset_closure hn',hdist⟩)

end Repeller

end OneSided
