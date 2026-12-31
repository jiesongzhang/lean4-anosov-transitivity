module

public import OneSided.VectorModelHull
public import OneSided.VectorModelSpan

/-!
# Extension of lattice automorphisms

Take the connected hull of the graph of a lattice automorphism in the
product group. The first projection is injective because the powers of
each vertical element remain in a compact set. Both projections are
surjective by the logarithmic span lemma. Linear algebra then recovers
the unique continuous group automorphism.
-/

@[expose] public section
noncomputable section
namespace OneSided.LogCoordinates.GroupChart
open Function Set Subgroup Module
open scoped Pointwise

variable {G W Γ : Type*} [Group G] [TopologicalSpace G] [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] [Group.IsNilpotent G]
    [IsTopologicalGroup G] [Group Γ] {N : Subgroup Γ} (P : GroupChart W G)
    (i : N →* G) (hi : Injective i) (hd : IsDiscrete (i.range : Set G))
    (hk : ∃ K : Set G, IsCompact K ∧ ∀ y, ∃ n, ∃ x ∈ K, i n * x = y)
    (t : N ≃* N) {K : Subgroup (G × G)}

include P hi hd in
theorem vertical_kernel (hr : Reps (i.prod (i.comp t.toMonoidHom)).range K)
    (y : G) (hy : ((1:G),y) ∈ K) : y = 1 := by
  have : T2Space G := P.Exp.symm.isEmbedding.t2Space
  obtain ⟨C,hC,-,hh⟩ := hr
  have hs := MalcevLattice.proper_of_discrete i hi hd _ (hC.image continuous_fst).inv
  have hcomp := (hs.image fun n => i (t n)).isCompact.mul (hC.image continuous_snd)
  symm
  apply P.equal_of_compact_powers _ _ hcomp
  intro k
  simp only [one_pow,inv_one,one_mul]
  obtain ⟨_,⟨n,rfl⟩,c,hc,he⟩ := hh _ (K.pow_mem hy k)
  have h1 : i n * c.1 = 1 := by simpa using congrArg Prod.fst he
  have h2 : i (t n) * c.2 = y^k := by simpa using congrArg Prod.snd he
  refine Set.mem_mul.mpr ⟨_,⟨n,?_,rfl⟩,_,⟨c,hc,rfl⟩,h2⟩
  show (i n)⁻¹ ∈ Prod.fst '' C
  exact ⟨c,hc,eq_inv_of_mul_eq_one_right h1⟩

include hi hd hk in
theorem linear_graph (r : Rooted K) (hc : IsClosed (K : Set (G × G)))
    (hr : Reps (i.prod (i.comp t.toMonoidHom)).range K)
    (hl : (i.prod (i.comp t.toMonoidHom)).range ≤ K) :
    ∃ L : W ≃L[ℝ] W, ∀ x y, (P.Exp x, P.Exp y) ∈ K ↔ L x = y := by
  let U := P.squareChart.logSpace K r hc
  let a := (LinearMap.fst ℝ W W).domRestrict U
  let b := (LinearMap.snd ℝ W W).domRestrict U
  have hn (n : N) : (P.Exp.symm (i n), P.Exp.symm (i (t n))) ∈ U := by
    change (P.Exp (P.Exp.symm (i n)), P.Exp (P.Exp.symm (i (t n)))) ∈ K
    rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
    exact hl ⟨n,rfl⟩
  have ha : Surjective a := by
    intro v
    have hs := P.log_span i hk (U.map (LinearMap.fst ℝ W W)) (fun n =>
      Submodule.mem_map.mpr ⟨_,hn n,rfl⟩) v
    obtain ⟨w,hw,he⟩ := Submodule.mem_map.mp hs
    exact ⟨⟨w,hw⟩,he⟩
  have hb : Surjective b := by
    intro v
    have hs := P.log_span i hk (U.map (LinearMap.snd ℝ W W)) (fun n =>
      Submodule.mem_map.mpr ⟨_,hn (t.symm n),by
        change P.Exp.symm (i (t (t.symm n))) = _
        rw [t.apply_symm_apply]⟩) v
    obtain ⟨w,hw,he⟩ := Submodule.mem_map.mp hs
    exact ⟨⟨w,hw⟩,he⟩
  have hai : Injective a := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨⟨x,y⟩,hxy⟩ (hx : x=0)
    change (P.Exp x,P.Exp y) ∈ K at hxy
    rw [hx,P.zero] at hxy
    have hy := P.vertical_kernel i hi hd t _ hxy (hr := hr)
    have hy' : y = 0 := P.Exp.injective (hy.trans P.zero.symm)
    exact Subtype.ext (Prod.ext hx hy')
  let A := LinearEquiv.ofBijective a ⟨hai,ha⟩
  let L := b.comp A.symm.toLinearMap
  have hL : Surjective L := hb.comp A.symm.surjective
  refine ⟨(LinearEquiv.ofBijective L
    ⟨LinearMap.injective_iff_surjective.mpr hL,hL⟩).toContinuousLinearEquiv,?_⟩
  intro x y
  change (x,y) ∈ U ↔ b (A.symm x) = y
  constructor
  · intro h
    let w : U := ⟨(x,y),h⟩
    change b (A.symm (A w)) = b w
    rw [A.symm_apply_apply]
  · intro h
    have he : (A.symm x).val = (x,y) := Prod.ext (A.apply_symm_apply x) h
    exact he ▸ (A.symm x).property

include P hi hd hk in
theorem extend_lattice : ∃ F : G ≃ₜ* G, ∀ n, F (i n) = i (t n) := by
  obtain ⟨K,r,hc,hr,hl⟩ := P.squareChart.hull (discrete_graph i hi hd t)
  obtain ⟨L,hL⟩ := P.linear_graph i hi hd hk t r hc hr hl
  let F := (P.Exp.symm.trans L.toHomeomorph).trans P.Exp
  have he (x y : G) : (x,y) ∈ K ↔ F x = y := by
    obtain ⟨v,rfl⟩ := P.Exp.surjective x
    obtain ⟨w,rfl⟩ := P.Exp.surjective y
    change (P.Exp v,P.Exp w) ∈ K ↔ P.Exp (L (P.Exp.symm (P.Exp v))) = P.Exp w
    rw [hL, Homeomorph.symm_apply_apply, P.Exp.injective.eq_iff]
  have hm (x y : G) : F (x*y) = F x * F y :=
    (he _ _).mp (K.mul_mem ((he x _).mpr rfl) ((he y _).mpr rfl))
  exact ⟨{ F with map_mul' := hm }, fun n => (he _ _).mp (hl ⟨n,rfl⟩)⟩

end OneSided.LogCoordinates.GroupChart

namespace OneSided.MalcevLattice
open Function Set LogCoordinates
variable {G W Γ : Type*} [Group G] [TopologicalSpace G] [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] [Group.IsNilpotent G]
    [IsTopologicalGroup G] [Group Γ] {N : Subgroup Γ} (P : GroupChart W G)
    (i : N →* G) (hi : Injective i) (hd : IsDiscrete (i.range : Set G))
    (hk : ∃ K : Set G, IsCompact K ∧ ∀ y, ∃ n, ∃ x ∈ K, i n * x = y)

include P hi hd hk in
/-- A discrete cocompact embedding is enough. Both existence and uniqueness
of continuous extensions are consequences. -/
theorem of_uniform : ∃ D : MalcevLattice N G, D.i = i :=
  of_embedding i hi hd hk (P.extend_lattice i hi hd hk) P

end OneSided.MalcevLattice
