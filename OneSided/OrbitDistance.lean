module

public import OneSided.OrbitJoin
public import OneSided.OrbitSubarc
public import OneSided.OrbitShift
public import OneSided.CoreArcs

/-!
# Distance from contracting paths

The hypotheses concern only the ambient metric. Short arcs are used inside
one orbit core. Long stable paths are obtained by pulling them back. We do
not assume any intrinsic metric, properness, or existence of shortest paths.
-/

@[expose] public section

open Set Function Metric Filter Topology unitInterval
namespace OneSided

variable {M : Type} [MetricSpace M] {g : M ≃ₜ M} {θ L : ℝ} {x y z : M}

namespace Reach

theorem refl (g : M ≃ₜ M) (θ : ℝ) (x : M) : Reach g θ 0 x x :=
  ⟨fun _ => x, rfl, rfl, by intros; simp⟩

theorem estimate (h : Reach g θ L x y) (n : ℕ) :
    dist (g^[n] x) (g^[n] y) ≤ θ ^ n * L := by
  obtain ⟨c,hx,hy,hc⟩ := h
  simpa [hx,hy,Subtype.dist_eq,Real.dist_eq] using hc n 0 1

theorem lower (h : Reach g θ L x y) : dist x y ≤ L := by
  simpa using h.estimate 0

theorem nonneg (h : Reach g θ L x y) : 0 ≤ L := dist_nonneg.trans h.lower

theorem mono {R : ℝ} (h : Reach g θ L x y) (ht : 0 ≤ θ) (hR : L ≤ R) :
    Reach g θ R x y := by
  obtain ⟨c,hx,hy,hc⟩ := h
  refine ⟨c,hx,hy,fun n a b => (hc n a b).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR (pow_nonneg ht n)) dist_nonneg

end Reach

/-- Ambient contraction on forward orbit cores. The inverse bound may
always be enlarged to make the product with the rate at least one. -/
structure OrbitRates (g : M ≃ₜ M) where
  γ : ℝ
  θ : ℝ
  H : ℝ
  radius_pos : 0 < γ
  nonneg : 0 ≤ θ
  lt : θ < 1
  H_ge : 1 ≤ H
  product : 1 ≤ H * θ
  inverse : ∀ p q, dist (g.symm p) (g.symm q) ≤ H * dist p q
  contract : ∀ x y z, y ∈ orbitCore g γ x → z ∈ orbitCore g γ x → ∀ n : ℕ,
    dist (g^[n] y) (g^[n] z) ≤ θ ^ n * dist y z

/-- The arc hypothesis is only on sufficiently close pairs in a forward core. -/
structure PathAtlas (g : M ≃ₜ M) extends OrbitRates g where
  δ : ℝ
  C : ℝ
  small_pos : 0 < δ
  C_pos : 0 < C
  arcs : CoreArcs g γ δ C

namespace PathAtlas

variable (A : PathAtlas g)

theorem core_center (x : M) : x ∈ orbitCore g A.γ x := by
  intro n
  rw [dist_self]
  exact A.radius_pos.le

theorem short (h : y ∈ orbitCore g A.γ x) (hs : dist x y < A.δ) :
    Reach g A.θ (A.C * dist x y) x y := by
  obtain ⟨c,hx,hy,hc,hd⟩ := A.arcs x y h hs
  refine ⟨c,hx,hy,fun n s t => (A.contract x _ _ (hc s) (hc t) n).trans ?_⟩
  rw [mul_assoc (A.θ^n)]
  exact mul_le_mul_of_nonneg_left (hd s t) (pow_nonneg A.nonneg n)

/-- Advancing a fixed number of steps takes every orbit core into the
short-arc regime. Pullback gives a common upper bound on intrinsic lifts. -/
theorem core_bound : ∃ R : ℝ, ∀ x y, y ∈ orbitCore g A.γ x → Reach g A.θ R x y := by
  have ht : Tendsto (fun n : ℕ => A.θ ^ n * A.γ) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one A.nonneg A.lt).mul_const A.γ
  obtain ⟨k,hk⟩ := (ht.eventually_lt_const A.small_pos).exists
  refine ⟨A.H ^ k * (A.C * A.γ), ?_⟩
  intro x y hy
  have hcore : g^[k] y ∈ orbitCore g A.γ (g^[k] x) := by
    intro i
    simpa only [iterate_add_apply] using hy (i+k)
  have hnear : dist (g^[k] x) (g^[k] y) < A.δ :=
    lt_of_le_of_lt ((A.contract x x y (A.core_center x) hy k).trans
      (mul_le_mul_of_nonneg_left ((dist_comm x y).le.trans (hy 0)) (pow_nonneg A.nonneg k))) hk
  have hh := (A.short hcore hnear).mono A.nonneg
    (mul_le_mul_of_nonneg_left ((dist_comm _ _).le.trans (hy k)) A.C_pos.le)
  exact hh.pull_iterate A.nonneg hh.nonneg A.H_ge A.product A.inverse

/-- Every point of the global stable set is reachable, including points
not lying in the initial local chart. -/
theorem finite (h : Asymptotic g y x) : ∃ L : ℝ, Reach g A.θ L x y := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp (h.eventually_lt_const A.radius_pos)
  have hc : g^[n] y ∈ orbitCore g A.γ (g^[n] x) := by
    intro k
    simpa only [iterate_add_apply] using (hn (k+n) (Nat.le_add_left _ _)).le
  obtain ⟨R,hR⟩ := A.core_bound
  have hr := hR _ _ hc
  exact ⟨_, hr.pull_iterate A.nonneg hr.nonneg A.H_ge A.product A.inverse⟩

theorem asymptotic (h : Reach g A.θ L x y) : Asymptotic g y x := by
  obtain ⟨c,hc⟩ := h
  simpa only [hc.2.1] using hc.asymptotic A.nonneg A.lt 1

end PathAtlas

/-- The carrier consists of actual ambient points on the stable set.
Its topology will be the intrinsic one, not the subtype topology. -/
@[ext] structure OrbitLeaf (A : PathAtlas g) (x : M) where
  pt : M
  stable : Asymptotic g pt x

namespace OrbitLeaf

variable {A : PathAtlas g} (p q r : OrbitLeaf A x)

def center (A : PathAtlas g) (x : M) : OrbitLeaf A x :=
  ⟨x, by simp [Asymptotic]⟩

theorem rates_nonempty : {L | Reach g A.θ L p.pt q.pt}.Nonempty := by
  obtain ⟨_,hp⟩ := A.finite p.stable
  obtain ⟨_,hq⟩ := A.finite q.stable
  exact ⟨_,hp.symm.join hq A.nonneg hp.nonneg hq.nonneg⟩

noncomputable def cost : ℝ := sInf {L | Reach g A.θ L p.pt q.pt}

theorem cost_le (h : Reach g A.θ L p.pt q.pt) : cost p q ≤ L :=
  csInf_le (show BddBelow {l | Reach g A.θ l p.pt q.pt} from
    ⟨0,fun _ h => Reach.nonneg h⟩) h

variable [CompactSpace M]

theorem minimizing : Reach g A.θ (cost p q) p.pt q.pt := by
  have hc : IsClosed {L | Reach g A.θ L p.pt q.pt} :=
    (reach_closed g A.θ).preimage
      (continuous_id.prodMk (continuous_const (y := (p.pt, q.pt))))
  exact hc.csInf_mem (p.rates_nonempty q) ⟨0,fun _ h => Reach.nonneg h⟩

noncomputable instance metric : MetricSpace (OrbitLeaf A x) where
  dist := cost
  dist_self u := le_antisymm (u.cost_le u (Reach.refl _ _ _)) (u.minimizing u).nonneg
  dist_comm u v := le_antisymm (u.cost_le v (v.minimizing u).symm) (v.cost_le u (u.minimizing v).symm)
  dist_triangle u v w := u.cost_le w ((u.minimizing v).join (v.minimizing w)
    A.nonneg (u.minimizing v).nonneg (v.minimizing w).nonneg)
  eq_of_dist_eq_zero := by
    intro u v huv
    exact OrbitLeaf.ext (dist_eq_zero.mp (le_antisymm
      ((u.minimizing v).lower.trans (le_of_eq huv)) dist_nonneg))

theorem reach_dist : Reach g A.θ (dist p q) p.pt q.pt := p.minimizing q

theorem dist_le (h : Reach g A.θ L p.pt q.pt) : dist p q ≤ L := p.cost_le q h

theorem ambient_le : dist p.pt q.pt ≤ dist p q := (p.reach_dist q).lower

theorem continuous_pt : Continuous (pt : OrbitLeaf A x → M) :=
  Metric.continuous_iff.mpr fun p ε hε => ⟨ε, hε, fun q h => (q.ambient_le p).trans_lt h⟩

end OrbitLeaf
end OneSided
