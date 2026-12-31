module

public import OneSided.MalcevRepCoordinates

/-!
# Adding a cyclic central factor

Write an element of the enlarged subgroup uniquely as h x^m. Conjugation
by x gives the polynomial flow used in multiplication. A second flow
interpolates the difference between g x^m g⁻¹ and x^m.
-/

@[expose] public section
noncomputable section
namespace OneSided.MalcevRep.Coordinates
open Function Subgroup

variable {Γ : Type*} [Group Γ] {H K : Subgroup Γ} [H.Normal] (C : Coordinates H)
    (x : Γ) (hc : ∀ g : Γ, g*x*g⁻¹*x⁻¹ ∈ H)
    (hi : ∀ k : ℤ, x^k ∈ H → k = 0)
    (hk : ∀ y, y ∈ K ↔ ∃ h ∈ H, ∃ n : ℤ, h*x^n = y)

include hi in
theorem mul_formula {u v : Γ} (hu : u ∈ H) (hv : v ∈ H) (m n : ℤ) :
    C.addCoord x (u*x^m*(v*x^n)) = (C.law.extend (C.act x)).op
      (C.addCoord x (u*x^m), C.addCoord x (v*x^n)) := by
  rw [C.addCoord_mul x hi hu,C.addCoord_mul x hi hv]
  have ha := Subgroup.Normal.conj_mem v hv (x^m)
  have he : u*x^m*(v*x^n) = u*(x^m*v*(x^m)⁻¹) * x^(m+n) := by rw [zpow_add]; group
  rw [he,C.addCoord_mul x hi (H.mul_mem hu ha),C.mul _ hu _ ha]
  simp only [Law.extend,head_pack,tail_pack,C.action_power x hv,Int.cast_add]

include hc hi in
theorem conj_formula (g : Γ) {u : Γ} (hu : u ∈ H) (m : ℤ) :
    C.addCoord x (g * (u*x^m) * g⁻¹) = (C.law.outer (C.act x) (C.act g)
      (C.c (defect g x 1))).map (C.addCoord x (u*x^m)) := by
  have ha := Subgroup.Normal.conj_mem _ hu g
  have hb := defect_mem x g hc m
  have he : g * (u*x^m) * g⁻¹ = (g*u*g⁻¹) * defect g x m * x^m := by unfold defect; group
  rw [C.addCoord_mul x hi hu,he,C.addCoord_mul x hi (H.mul_mem ha hb),C.mul _ ha _ hb]
  simp only [Law.outer,head_pack,tail_pack,C.defect_power x g hc,C.conj _ _ hu]

def extend (hc : ∀ g : Γ, g*x*g⁻¹*x⁻¹ ∈ H) (hi : ∀ k : ℤ, x^k ∈ H → k = 0)
    (hk : ∀ y, y ∈ K ↔ ∃ h ∈ H, ∃ n : ℤ, h*x^n = y) : Coordinates K where
  d := C.d+1
  c := C.addCoord x
  inj := by
    intro y hy z hz he
    obtain ⟨u,hu,m,rfl⟩ := (hk _).mp hy
    obtain ⟨v,hv,n,rfl⟩ := (hk _).mp hz
    rw [C.addCoord_mul x hi hu,C.addCoord_mul x hi hv] at he
    have hmn : m = n := Int.cast_injective (α := ℝ) (congrArg head he)
    have huv : u = v := C.inj hu hv (by simpa only [tail_pack] using congrArg tail he)
    rw [hmn,huv]
  int := by
    intro y hy
    obtain ⟨u,hu,m,rfl⟩ := (hk _).mp hy
    rw [C.addCoord_mul x hi hu]
    exact (C.int _ hu).pack _
  onto := by
    intro v hv
    obtain ⟨m,hm⟩ := hv 0
    obtain ⟨u,hu,he⟩ := C.onto _ hv.tail
    refine ⟨u*x^m,(hk _).mpr ⟨u,hu,m,rfl⟩,?_⟩
    rw [C.addCoord_mul x hi hu,he,← hm]
    exact pack_head_tail _
  one := by
    simpa only [zpow_zero,mul_one,Int.cast_zero,C.one,pack_zero]
      using C.addCoord_mul x hi H.one_mem 0
  law := C.law.extend (C.act x)
  mul := by
    intro y hy z hz
    obtain ⟨u,hu,m,rfl⟩ := (hk _).mp hy
    obtain ⟨v,hv,n,rfl⟩ := (hk _).mp hz
    exact C.mul_formula x hi hu hv m n
  act g := C.law.outer (C.act x) (C.act g) (C.c (defect g x 1))
  conj := by
    intro g y hy
    obtain ⟨u,hu,m,rfl⟩ := (hk _).mp hy
    exact C.conj_formula x hc hi g hu m

end OneSided.MalcevRep.Coordinates
