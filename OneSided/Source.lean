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
namespace OneSided

variable {M : Type} [MetricSpace M]

/-- A stable-saturated set with relative backward visits either witnesses
transitivity on the whole space or gives a proper repeller. -/
theorem SaturatedCore.transitive_or_repeller {g : M ≃ₜ M} {K : Set M} (hK : SaturatedCore g K)
    (visits : ∀ U W : Set M, IsOpen U → IsOpen W → (U ∩ K).Nonempty →
      (W ∩ K).Nonempty → ∀ N : ℕ, ∃ n ≥ N, ∃ z ∈ U ∩ K, g.symm^[n] z ∈ W)
    (trap : ∃ V : Set M, IsOpen V ∧ K ⊆ V ∧ MapsTo g.symm (closure V) V ∧
      ∀ x : M, (∀ n : ℕ, g^[n] x ∈ V) → x ∈ K) :
    Transitive g ∨ Nonempty (Repeller g) := by
  by_cases hall : K = univ
  · left
    apply transitive_iff.mpr
    intro U V hu hu' hv hv'
    obtain ⟨n,_,z,⟨hz,_⟩,he⟩ := visits V U hv hu (by simpa [hall]) (by simpa [hall]) 0
    refine ⟨n, _, he, ?_⟩
    rwa [(show LeftInverse (⇑g) (⇑g.symm) from g.right_inv).iterate n]
  · obtain ⟨V,hv,hkv,ht,hm⟩ := trap
    have hpr : V ≠ univ := fun h => hall (eq_univ_of_forall fun x => hm x fun _ => h ▸ mem_univ _)
    exact Or.inr ⟨⟨K, V, hK.1, hK.2.1, hv, hpr, hkv, ht, hK.2.2.1, hm, visits⟩⟩

variable [CompactSpace M] [Nonempty M] {g : M ≃ₜ M}

/-- The source argument uses only uniform shrinking in the two time directions. -/
theorem UniformBrackets.transitive_or_repeller {γ ε : ℝ} (B : UniformBrackets g γ ε)
    (hf : CoreDecay g γ) : Transitive g ∨ Nonempty (Repeller g) := by
  obtain ⟨K,hK,hmin⟩ := minimal_saturated g
  exact hK.transitive_or_repeller
    (hK.late_visits hmin (fun _ => lateSet.saturated_of_uniform B hf hK))
    (B.core_trap hK.1 hK.2.2.1 hK.2.2.2 hf.asymptotic)

variable {S : M → Type} [∀ x, MetricSpace (S x)] {o : ∀ x, S x} {incl : ∀ x, S x → M}

/-- No cyclic decomposition, shadowing or mixing assumption is needed. -/
theorem OrbitBrackets.transitive_or_repeller (B : OrbitBrackets g S o incl) :
    Transitive g ∨ Nonempty (Repeller g) := by
  obtain ⟨K,hK,hmin⟩ := minimal_saturated g
  exact hK.transitive_or_repeller (B.late_visits hK hmin)
    (B.core_trap hK.1 hK.2.2.1 hK.2.2.2 B.core_asymptotic)

end OneSided
