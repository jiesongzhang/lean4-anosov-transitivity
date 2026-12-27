module

public import OneSided.LateVisits
public import OneSided.CoreTrap

/-!
# A transitive source from orbit brackets

For a compact metric homeomorphism, the fixed-scale bracket assumptions
give a minimal closed invariant union of stable sets. It has arbitrarily
late visits and a strict inverse trapping neighborhood. If it is proper
it is a repeller in the sense used by the volume argument.
-/

@[expose] public section

open Set Function
namespace OneSided.OrbitBrackets

variable {M : Type} [MetricSpace M] [CompactSpace M] [Nonempty M]
  {g : M ≃ₜ M} {S : M → Type} [∀ x, MetricSpace (S x)]
  {o : ∀ x, S x} {incl : ∀ x, S x → M}

/-- No cyclic decomposition, shadowing or mixing assumption is needed. -/
theorem transitive_or_repeller (B : OrbitBrackets g S o incl) :
    Transitive g ∨ Nonempty (Repeller g) := by
  obtain ⟨K,hK,hmin⟩ := minimal_saturated g
  have visits := B.late_visits hK hmin
  by_cases hall : K = univ
  · left
    apply transitive_iff.mpr
    intro U V hu hu' hv hv'
    obtain ⟨n,_,z,⟨hz,_⟩,he⟩ := visits V U hv hu (by simpa [hall]) (by simpa [hall]) 0
    refine ⟨n, _, he, ?_⟩
    rwa [(show LeftInverse (⇑g) (⇑g.symm) from g.right_inv).iterate n]
  · obtain ⟨V,hv,hkv,ht,hm⟩ := B.core_trap hK.1 hK.2.2.1 hK.2.2.2 B.core_asymptotic
    have hpr : V ≠ univ := fun h => hall (eq_univ_of_forall fun x => hm x fun _ => h ▸ mem_univ _)
    exact Or.inr ⟨⟨K, V, hK.1, hK.2.1, hv, hpr, hkv, ht, hK.2.2.1, hm, visits⟩⟩

end OneSided.OrbitBrackets
