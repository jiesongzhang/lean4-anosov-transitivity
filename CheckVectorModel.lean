import OneSided.VectorModelContraction
import OneSided.VectorModelLattice
import OneSided.VectorModelGroup
import OneSided.VectorModelNet
import OneSided.VectorModelInfranil
import OneSided.VectorModelGraph
import OneSided.VectorModelCompletion

-- Real coordinates, vanishing brackets and lattice normalization.
#print axioms OneSided.VectorLog.of_isLieAbelian
#print axioms OneSided.VectorLog.isZLattice
#print axioms OneSided.VectorLog.exists_standard_coordinates
#print axioms OneSided.VectorLog.exists_torus_equiv
#print axioms OneSided.unstable_contraction_of_intertwining
#print axioms OneSided.abelian_model_of_eq11_intertwining

-- The Lie algebra, complexification and stable geometry from group coordinates.
#print axioms OneSided.LogCoordinates.dyadic_product
#print axioms OneSided.LogCoordinates.GroupChart.jacobi
#print axioms OneSided.LogCoordinates.GroupChart.toExponential
#print axioms OneSided.LogCoordinates.GroupChart.lie_nilpotent
#print axioms OneSided.ExponentialChart.mul_mod_derived
#print axioms OneSided.ExponentialChart.complexLinear_bracket
#print axioms OneSided.complexLieInclusion_realForm
#print axioms OneSided.ExponentialChart.stable_geometry
#print axioms OneSided.AnosovSplitting.classification_of_nilpotent
#print axioms OneSided.CenteredFamily.classification_of_nilpotent

-- Finite holonomy and the affine quotient.
#print axioms OneSided.AffineDeck.metric_left
#print axioms OneSided.AffineDeck.metric_deck
#print axioms OneSided.AffineDeck.metric_proper
#print axioms OneSided.AffineDeck.orbitNet
#print axioms OneSided.AnosovSplitting.classification_of_infranil
#print axioms OneSided.CenteredFamily.classification_of_infranil

-- Extension of automorphisms, the finite extension and a prescribed normalizer.
#print axioms OneSided.LogCoordinates.GroupChart.linearCosets
#print axioms OneSided.LogCoordinates.GroupChart.rooted_normalizer
#print axioms OneSided.LogCoordinates.GroupChart.hull
#print axioms OneSided.LogCoordinates.GroupChart.discrete_completion
#print axioms OneSided.LogCoordinates.GroupChart.log_span
#print axioms OneSided.LogCoordinates.GroupChart.extend_lattice
#print axioms OneSided.LogCoordinates.GroupChart.extensions_unique
#print axioms OneSided.MalcevLattice.of_uniform
#print axioms OneSided.MalcevLattice.characteristic_of_virtual
#print axioms OneSided.MalcevLattice.exact_offsets
#print axioms OneSided.MalcevLattice.affine_fixed
#print axioms OneSided.MalcevLattice.realize
