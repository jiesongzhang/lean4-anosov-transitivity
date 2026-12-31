import OneSided.MalcevRep
import OneSided.MalcevRepHirsch
import OneSided.MalcevRepHaar

/-!
# Checks for Malcev completion

The classification uses `OneSided.malcevCompletion`, proved in
`OneSided.MalcevRep`. The proof passes to the quotient by finite
torsion. An isolated cyclic series then gives triangular integral
coordinates. Integer-grid polynomial identities extend multiplication
and powers to real points. Differentiating the power curves produces
the global exponential chart.

The supplementary files give stronger statements independently of
the classification. `RealCompletion.universal` extends a discrete
homomorphism uniquely, using the connected hull of its graph.
`RealCompletion.map_exact` preserves exact sequences, and
`malcevRank_add` identifies the corresponding dimension formula.
`MalcevRepHaar` identifies Haar measure and the normalized domain.
-/

-- Group-theoretic induction.
#print axioms OAI.CriticalPercolation.nilpotent_subgroup_fg
#print axioms OneSided.nil_torsion_quotient
#print axioms OneSided.nil_cyclic_induction

-- Polynomial recurrence, including negative integer times.
#print axioms OneSided.MalcevRep.Poly.discrete_primitive
#print axioms OneSided.MalcevRep.Tri.polynomial_inverse
#print axioms OneSided.MalcevRep.solution
#print axioms OneSided.MalcevRep.Flow.integer
#print axioms OneSided.MalcevRep.Coordinates.extend

-- Real powers, logarithm, group and discrete embedding.
#print axioms OneSided.MalcevRep.RealLaw.pow_pow
#print axioms OneSided.MalcevRep.RealLaw.log_tri
#print axioms OneSided.MalcevRep.RealLaw.line
#print axioms OneSided.MalcevRep.Point.central
#print axioms OneSided.MalcevRep.RealLaw.chart
#print axioms OneSided.MalcevRep.Coordinates.embed_injective
#print axioms OneSided.MalcevRep.Coordinates.embed_discrete

-- Unconditional Malcev representation and completion.
#print axioms OneSided.MalcevRep.coordinates
#print axioms OneSided.MalcevRep.representation
#print axioms OneSided.discreteRepresentation
#print axioms OneSided.malcevCompletion

-- Cocompactness, uniqueness and functoriality.
#print axioms OneSided.MalcevRep.Tri.reduce
#print axioms OneSided.MalcevRep.Coordinates.embed_cocompact
#print axioms OneSided.LogCoordinates.GroupChart.extend_lattice_hom
#print axioms OneSided.LogCoordinates.GroupChart.universal
#print axioms OneSided.RealCompletion.exists_completion
#print axioms OneSided.RealCompletion.mem_kernel_iff
#print axioms OneSided.RealCompletion.universal
#print axioms OneSided.RealCompletion.map_comp
#print axioms OneSided.RealCompletion.equiv_unique

-- Exactness, dimension, polynomial coordinates and Haar measure.
#print axioms OneSided.RealCompletion.map_bijective_iff
#print axioms OneSided.RealCompletion.range_map_eq_ker
#print axioms OneSided.RealCompletion.dim_add
#print axioms OneSided.MalcevRep.Coordinates.prolong_unique
#print axioms OneSided.MalcevRep.Coordinates.prolong_inverse
#print axioms OneSided.malcevRank_eq_zero
#print axioms OneSided.malcevRank_free
#print axioms OneSided.malcevRank_add
#print axioms OneSided.malcevRank_finiteIndex
#print axioms OneSided.malcevRank_coordinates
#print axioms OneSided.MalcevRep.Tri.det
#print axioms OneSided.MalcevRep.Tri.measurePreserving_poly
#print axioms OneSided.MalcevRep.Coordinates.fundamental

/-!
Additional checks starting from a finitely generated nilpotent group.

* No injectivity assumption is made about the original group
  homomorphism or about the map to be extended.
* A torsion-free group admits triangular coordinates in which the
  embedded lattice has an explicit fundamental cube of Haar measure one.
* The real rank is additive on an arbitrary normal subgroup and its quotient.
-/

open OneSided Function Set

example (Γ : Type) [Group Γ] [Group.FG Γ] [Group.IsNilpotent Γ] :
    ∃ C : RealCompletion Γ, Finite C.i.ker ∧ IsDiscrete (C.i.range : Set C.G) ∧
      ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [Group.IsNilpotent H]
        (d : ℕ), LogCoordinates.GroupChart (RealCoords d) H →
        ∀ f : Γ →* H, ∃! F : C.G →ₜ* H, ∀ g, F (C.i g) = f g := by
  obtain ⟨C⟩ := RealCompletion.exists_completion Γ
  exact ⟨C,C.finite,C.discrete,fun _ _ _ _ _ _ Q f => C.universal Q f⟩

open OneSided.MalcevRep MeasureTheory in
example (Γ : Type) [Group Γ] [Group.FG Γ] [Group.IsNilpotent Γ]
    (ht : ∀ x : Γ, IsOfFinOrder x → x = 1) :
    ∃ C : Coordinates (⊤ : Subgroup Γ), C.d = malcevRank Γ ∧ Injective C.embed ∧
      (Point.haar C.realLaw).IsHaarMeasure ∧ (Point.haar C.realLaw).IsMulRightInvariant ∧
      IsFundamentalDomain C.embed.range (Point.domain C.realLaw) (Point.haar C.realLaw) ∧
      Point.haar C.realLaw (Point.domain C.realLaw) = 1 := by
  obtain ⟨C⟩ := coordinates ht
  exact ⟨C,(malcevRank_coordinates C).symm,C.embed_injective,
    inferInstance,inferInstance,C.fundamental⟩

example (Γ : Type) [Group Γ] [Group.FG Γ] [Group.IsNilpotent Γ]
    (N : Subgroup Γ) [N.Normal] :
    let _ : Group.FG N := OAI.CriticalPercolation.nilpotent_subgroup_fg Γ N
    malcevRank (Γ ⧸ N) + malcevRank N = malcevRank Γ := by
  let _ : Group.FG N := OAI.CriticalPercolation.nilpotent_subgroup_fg Γ N
  apply malcevRank_add N.subtype (QuotientGroup.mk' N)
  · ext x
    rw [MonoidHom.mem_ker]
    exact ⟨by rintro ⟨a,rfl⟩; exact (QuotientGroup.eq_one_iff _).mpr a.property,
      fun h => ⟨⟨x,(QuotientGroup.eq_one_iff _).mp h⟩,rfl⟩⟩
  · rw [(MonoidHom.ker_eq_bot_iff _).mpr N.subtype_injective]
    infer_instance
  · rw [MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective N)]
    infer_instance
