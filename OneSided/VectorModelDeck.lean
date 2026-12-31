module

public import OneSided.SpectrumBridgeAffineLift
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Discrete affine actions with finite linear holonomy

The identity translation is isolated. For fixed linear part this
separates the translation offsets uniformly on compact sets, giving
proper discontinuity. Torsion freeness then rules out stabilizers.
-/

@[expose] public section
noncomputable section
namespace OneSided
open Set Function Filter Topology

/-- A discrete, torsion-free affine group. The discreteness condition is
written at the identity, where the linear part is locally fixed because
the linear holonomy group is finite. -/
structure AffineDeck (G Γ : Type*) [Group G] [TopologicalSpace G] [Group Γ] where
  a : Γ → G
  B : Γ → G ≃ₜ* G
  mul : ∀ g h x, a (g*h) * B (g*h) x = a g * B g (a h * B h x)
  finite : (range (fun g => (B g).toHomeomorph)).Finite
  isolated : ∃ U ∈ 𝓝 (1 : G), ∀ g, (∀ x, B g x = x) → a g ∈ U → g = 1
  torsion_free : ∀ g : Γ, IsOfFinOrder g → g = 1

namespace AffineDeck

variable {G Γ : Type*} [Group G] [TopologicalSpace G] [Group Γ]
    (D : AffineDeck G Γ)

def act (g : Γ) (x : G) := D.a g * D.B g x

theorem mul_act (g h : Γ) (x : G) : D.act (g*h) x = D.act g (D.act h x) := D.mul g h x

theorem one_act (x : G) : D.act 1 x = x := by
  have h := D.mul_act 1 1 x
  rw [one_mul] at h
  exact ((D.B 1).injective (mul_left_cancel h)).symm

@[instance_reducible] def action : MulAction Γ G where
  smul := D.act
  one_smul := D.one_act
  mul_smul := D.mul_act

theorem offset_mul (g h : Γ) : D.a (g*h) = D.a g * D.B g (D.a h) := by
  simpa only [map_one, mul_one] using D.mul g h 1

theorem part_mul (g h : Γ) (x : G) : D.B (g*h) x = D.B g (D.B h x) := by
  have he := D.mul g h x
  rw [D.offset_mul, map_mul, ← mul_assoc] at he
  exact mul_left_cancel he

def hol : Γ →* (G ≃ₜ G) := MonoidHom.mk' (fun g => (D.B g).toHomeomorph)
  fun g h => Homeomorph.ext (D.part_mul g h)

abbrev N := D.hol.ker

theorem diff (g h : Γ) (he : D.hol g = D.hol h) :
    (∀ x, D.B (g*h⁻¹) x = x) ∧ D.a (g*h⁻¹) = D.a g * (D.a h)⁻¹ := by
  have ht (x : G) : D.B (g*h⁻¹) x = x := by
    have ha : D.hol (g*h⁻¹) = 1 := by rw [map_mul, map_inv, he, mul_inv_cancel]
    exact DFunLike.congr_fun ha x
  refine ⟨ht, ?_⟩
  have ha := D.offset_mul (g*h⁻¹) h
  rw [inv_mul_cancel_right, ht] at ha
  rw [ha, mul_inv_cancel_right]

variable [IsTopologicalGroup G]

theorem finite_offsets {K : Set G} (hk : IsCompact K) : (D.a ⁻¹' K).Finite := by
  obtain ⟨U, hu, hu'⟩ := D.isolated
  have hn (x : G) : ∃ V : Set G, IsOpen V ∧ x ∈ V ∧ ∀ u ∈ V, ∀ v ∈ V, u*v⁻¹ ∈ U := by
    have hm : Continuous (fun p : G × G => p.1*p.2⁻¹) := continuous_fst.mul continuous_snd.inv
    have hm' := (hm.tendsto (x,x)) (show U ∈ 𝓝 (x*x⁻¹) by simpa using hu)
    obtain ⟨A,ha,B,hb,h⟩ := mem_nhds_prod_iff.mp hm'
    obtain ⟨V,hv,ho,hx⟩ := mem_nhds_iff.mp (inter_mem ha hb)
    exact ⟨V,ho,hx,fun u hu v hv' => h (show (u,v) ∈ A ×ˢ B from ⟨(hv hu).1,(hv hv').2⟩)⟩
  choose V ho hx hv using hn
  have hf (x : G) : (D.a ⁻¹' V x).Finite := by
    apply Set.Finite.of_injOn (f := D.hol) (t := range D.hol) (fun g _ => ⟨g,rfl⟩) _ D.finite
    intro g hg h hh he
    obtain ⟨hb, ha⟩ := D.diff g h he
    exact mul_inv_eq_one.mp (hu' _ hb (ha.symm ▸ hv x _ hg _ hh))
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover V ho (fun x _ => mem_iUnion.mpr ⟨x, hx x⟩)
  apply (s.finite_toSet.biUnion (fun x _ => hf x)).subset
  intro g hg
  obtain ⟨x,hx,hg'⟩ := mem_iUnion₂.mp (hs hg)
  exact mem_iUnion₂.mpr ⟨x,hx,hg'⟩

theorem continuous : letI := D.action; ContinuousConstSMul Γ G :=
  letI := D.action
  ⟨fun g => continuous_const.mul (D.B g).toHomeomorph.continuous⟩

theorem proper : letI := D.action; ProperlyDiscontinuousSMul Γ G := by
  let _ := D.action
  constructor
  intro K L hK hL
  let U (b : G ≃ₜ G) := (fun p : G × G => p.1 * (b p.2)⁻¹) '' (L ×ˢ K)
  have hu (b : G ≃ₜ G) : IsCompact (U b) :=
    (hL.prod hK).image (continuous_fst.mul (b.continuous.comp continuous_snd).inv)
  apply (D.finite.biUnion (fun b _ => D.finite_offsets (hu b))).subset
  rintro g ⟨_, ⟨x,hx,rfl⟩, hy⟩
  apply mem_iUnion₂.mpr
  refine ⟨(D.B g).toHomeomorph, ⟨g,rfl⟩, (D.act g x,x), ⟨hy,hx⟩, ?_⟩
  exact mul_inv_cancel_right _ _

theorem free : letI := D.action; IsCancelSMul Γ G := by
  let _ := D.action
  have : ProperlyDiscontinuousSMul Γ G := D.proper
  apply isCancelSMul_iff_eq_one_of_smul_eq.mpr
  intro g x h
  let H := MulAction.stabilizer Γ x
  have : Finite H := Set.finite_coe_iff.mpr (ProperlyDiscontinuousSMul.finite_stabilizer x)
  let a : H := ⟨g, h⟩
  apply D.torsion_free
  obtain ⟨k,hk,hpow⟩ := (isOfFinOrder_of_finite a).exists_pow_eq_one
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨k,hk,?_⟩
  exact congrArg Subtype.val hpow

end AffineDeck
end OneSided
