module

public import OneSided.Plaques

/-!
# A cyclic basic repeller and the mixing alternative

The spectral input is an inverse trapping neighborhood and the cyclic
decomposition of its maximal invariant set. Both may be the whole space.
The proof derives late backward visits from mixing on one cyclic piece.
If the neighborhood is all of a connected compact space, the pieces cannot
be separated, so one piece fills the space.
-/

@[expose] public section

namespace OneSided

open Function Filter Set

variable {M : Type} [MetricSpace M]

/-- Topological mixing for nonnegative iterates. -/
def Mixing (f : M → M) : Prop :=
  ∀ U V : Set M, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
    ∀ᶠ n : ℕ in atTop, ∃ x ∈ U, f^[n] x ∈ V

theorem Mixing.transitive {f : M → M} (h : Mixing f) : Transitive f := by
  rw [transitive_iff]
  intro U V hu u hv v
  exact (h U V hu u hv v).exists

/-- Treat the finitely many remainders at once, with a common lower bound
on the quotient of the return time by the iterate length. -/
theorem mixing_of_iterate {f : M ≃ₜ M} {N : ℕ} (hN : 0 < N)
    (h : Mixing ((⇑f)^[N])) : Mixing f := by
  intro U V hu u hv v
  have hall : ∀ᶠ k : ℕ in atTop, ∀ i : Fin N,
      ∃ x ∈ U, ((⇑f)^[N])^[k] x ∈ f^[i.val] ⁻¹' V := by
    apply eventually_all.mpr
    intro i
    obtain ⟨y,hy⟩ := v
    obtain ⟨z,hz⟩ := f.surjective.iterate i.val y
    exact h U _ hu u (hv.preimage (f.continuous.iterate _)) ⟨z, by rwa [mem_preimage, hz]⟩
  obtain ⟨m,hm⟩ := eventually_atTop.mp hall
  filter_upwards [eventually_ge_atTop (m*N)] with n hn
  obtain ⟨x,hx,hv'⟩ := hm (n/N) ((Nat.le_div_iff_mul_le hN).mpr hn) ⟨n%N,Nat.mod_lt n hN⟩
  refine ⟨x,hx,?_⟩
  change f^[n%N] (((⇑f)^[N])^[n/N] x) ∈ V at hv'
  rwa [← iterate_mul, ← iterate_add_apply, Nat.mod_add_div] at hv'

/-- Input from the filtration and cyclic decomposition theorems. The orbit
of `base` runs through the closed pieces of a source basic set. For the
argument below it suffices to have disjointness from the initial piece.
Relative open sets are expressed as intersections with ambient open sets. -/
structure Spectral (g : M ≃ₜ M) where
  V : Set M
  open_V : IsOpen V
  trapping : MapsTo g.symm (closure V) V
  period : ℕ
  positive : 0 < period
  base : Set M
  closed : IsClosed base
  occupied : base.Nonempty
  decomposition : ∀ x, (∀ n : ℕ, g^[n] x ∈ V) ↔
    ∃ i : Fin period, x ∈ g^[i.val] '' base
  separated : ∀ i : Fin period, 0 < i.val → Disjoint base (g^[i.val] '' base)
  cyclic : ∀ U W : Set M, IsOpen U → IsOpen W → (U ∩ base).Nonempty → (W ∩ base).Nonempty →
    ∀ᶠ n : ℕ in atTop, ∃ x ∈ U ∩ base, ((⇑g)^[period])^[n] x ∈ W ∩ base

namespace Spectral

variable {g : M ≃ₜ M} (s : Spectral g)

/-- The source basic set, without a properness assumption. -/
def core : Set M := {x | ∀ n : ℕ, g^[n] x ∈ s.V}

theorem core_eq : s.core = ⋃ i : Fin s.period, g^[i.val] '' s.base := by
  ext x
  rw [mem_iUnion]
  exact s.decomposition x

theorem base_subset : s.base ⊆ s.core := by
  intro x hx
  exact (s.decomposition x).mpr ⟨⟨0,s.positive⟩,x,hx,rfl⟩

theorem invariant (x : M) : g x ∈ s.core ↔ x ∈ s.core := by
  constructor
  · intro hx n
    cases n with
    | zero =>
      have h : g x ∈ s.V := hx 0
      simpa using s.trapping (subset_closure h)
    | succ n => rw [iterate_succ_apply]; exact hx n
  · intro hx n
    rw [← iterate_succ_apply]
    exact hx (n+1)

/-- Choose a starting phase in `W` and a final phase in `U`. A long visit
under the period map goes forward between their pullbacks on the base.
Reversing that orbit segment gives the required backward visit. -/
theorem visits (U W : Set M) (hu : IsOpen U) (hw : IsOpen W)
    (hu' : (U ∩ s.core).Nonempty) (hw' : (W ∩ s.core).Nonempty) (N : ℕ) :
    ∃ n ≥ N, ∃ x ∈ U ∩ s.core, g.symm^[n] x ∈ W := by
  obtain ⟨u,huu,hur⟩ := hu'
  obtain ⟨w,hww,hwr⟩ := hw'
  obtain ⟨i,a,ha,rfl⟩ := (s.decomposition w).mp hwr
  obtain ⟨j,b,hb,rfl⟩ := (s.decomposition u).mp hur
  have hmix := s.cyclic (g^[i.val] ⁻¹' W) (g^[j.val] ⁻¹' U)
    (hw.preimage (g.continuous.iterate _)) (hu.preimage (g.continuous.iterate _))
    ⟨a,hww,ha⟩ ⟨b,huu,hb⟩
  obtain ⟨k,hk,z,⟨hz,_⟩,h₁,h₂⟩ := ((eventually_ge_atTop (N+i.val)).and hmix).exists
  have hp := Nat.le_mul_of_pos_left k s.positive
  let n := j.val + s.period * k - i.val
  let y := ((⇑g)^[s.period])^[k] z
  have hn : n + i.val = j.val + s.period * k := Nat.sub_add_cancel (by omega)
  have heq : g^[n] (g^[i.val] z) = g^[j.val] y := by
    rw [← iterate_add_apply, hn, iterate_add_apply, iterate_mul]
  refine ⟨n, by omega, g^[j.val] y, ⟨h₁,(s.decomposition _).mpr ⟨j,y,h₂,rfl⟩⟩,?_⟩
  rw [← heq, (show LeftInverse (⇑g.symm) (⇑g) from g.left_inv).iterate n]
  exact hz

variable [CompactSpace M]

theorem closed_core : IsClosed s.core := by
  rw [s.core_eq]
  exact isClosed_iUnion_of_finite fun i =>
    (s.closed.isCompact.image (g.continuous.iterate i.val)).isClosed

/-- A proper inverse trapping neighborhood yields all the fields used
by the geometric exclusion argument. -/
def repeller (hp : s.V ≠ univ) : Repeller g where
  R := s.core
  V := s.V
  closed_R := s.closed_core
  occupied := s.occupied.mono s.base_subset
  open_V := s.open_V
  proper := hp
  inside := fun _ hx => hx 0
  trapping := s.trapping
  invariant := s.invariant
  maximal := fun _ hx => hx
  visits := s.visits

variable [PreconnectedSpace M]

theorem base_full (h : s.V = univ) : s.base = univ := by
  have hcompl : s.baseᶜ =
      ⋃ i : {i : Fin s.period // 0 < i.val}, g^[i.val.val] '' s.base := by
    ext x
    rw [mem_iUnion]
    constructor
    · intro hx
      obtain ⟨i,z,hz,rfl⟩ := (s.decomposition x).mp (by simp [h])
      by_cases hi : i.val = 0
      · exact (hx (by simpa [hi] using hz)).elim
      · exact ⟨⟨i,Nat.pos_of_ne_zero hi⟩,z,hz,rfl⟩
    · rintro ⟨i,hi⟩ hx
      exact disjoint_left.mp (s.separated i.val i.property) hx hi
  have hc : IsClosed s.baseᶜ := by
    rw [hcompl]
    exact isClosed_iUnion_of_finite fun i =>
      (s.closed.isCompact.image (g.continuous.iterate i.val.val)).isClosed
  exact (isClopen_iff.mp ⟨s.closed, isClosed_compl_iff.mp hc⟩).resolve_left s.occupied.ne_empty

theorem mixing_of_full (h : s.V = univ) : Mixing g := by
  apply mixing_of_iterate s.positive
  intro U W hu u hw w
  have hmix := s.cyclic U W hu hw
  simp only [s.base_full h, inter_univ] at hmix
  exact hmix u w

include s

theorem alternative : Transitive g ∨ Nonempty (Repeller g) := by
  by_cases h : s.V = univ
  · exact Or.inl (s.mixing_of_full h).transitive
  · exact Or.inr ⟨s.repeller h⟩

theorem mixing (h : IsEmpty (Repeller g)) : Mixing g := by
  apply s.mixing_of_full
  by_contra hne
  exact h.false (s.repeller hne)

end Spectral
end OneSided
