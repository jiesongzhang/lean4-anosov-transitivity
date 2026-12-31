import OneSided.SpectrumBridgeGroup
import OneSided.SpectrumBridgeGroupExpansive
import OneSided.SpectrumBridgeCriterion

-- Spectral rigidity on the stable leaf.
#print axioms OneSided.SpectrumBridge.LogChart.jacobian
#print axioms OneSided.SpectrumBridge.LogChart.right_haar
#print axioms OneSided.SpectrumBridge.LogChart.slow
#print axioms OneSided.SpectrumBridge.LiftedLeaf.estimate
#print axioms OneSided.SpectrumBridge.LiftedLeaf.equal_moduli
#print axioms OneSided.BlockCharts.RegularCharts.one_circle_of_power
#print axioms OneSided.AnosovSplitting.one_circle

-- Dimension, including the topological argument.
#print axioms OneSided.SpectrumBridge.Dominance.fully_colored
#print axioms OneSided.SpectrumBridge.simplex.intersection
#print axioms OneSided.SpectrumBridge.finrank_eq_of_chart
#print axioms OneSided.AnosovSplitting.stable_dimension
#print axioms OneSided.AnosovSplitting.one_circle_of_conjugacy
#print axioms OneSided.CenteredFamily.one_circle_of_conjugacy

-- Changing the origin of an affine lift.
#print axioms OneSided.SpectrumBridge.no_fixed_twist
#print axioms OneSided.AffineLift.unique_fixed
#print axioms OneSided.AnosovSplitting.classification_of_nilpotent_lift
#print axioms OneSided.CenteredFamily.classification_of_nilpotent_lift

-- Global shadowing, automatic hyperbolicity and the lattice realization.
#print axioms OneSided.SpectrumBridge.linear_gap
#print axioms OneSided.SpectrumBridge.bounded_solution
#print axioms OneSided.SpectrumBridge.hyperbolic_dynamics
#print axioms OneSided.SpectrumBridge.affine_expansive
#print axioms OneSided.SpectrumBridge.source_shadow
#print axioms OneSided.SpectrumBridge.automatic_affine
#print axioms OneSided.ProductCover.HasQuantitativePower.automatic_hyperbolic
#print axioms OneSided.MalcevLattice.finite_torsion_classes
#print axioms OneSided.ProductCover.HasQuantitativePower.lattice_torsion_free
#print axioms OneSided.ProductCover.HasQuantitativePower.affine_of_lattice

-- The virtually abelian case and the converse.
#print axioms OneSided.SpectrumBridge.Integer.free_core
#print axioms OneSided.SpectrumBridge.Integer.model
#print axioms OneSided.ProductCover.HasQuantitativePower.virtually_abelian
#print axioms OneSided.AnosovSplitting.classification_of_virtually_abelian
#print axioms OneSided.CenteredFamily.classification_of_virtually_abelian
#print axioms OneSided.CenteredFamily.classification_of_virtual_liminf
#print axioms OneSided.TorusClassification.dimension
#print axioms OneSided.TorusClassification.fundamental
#print axioms OneSided.AnosovSplitting.torus_iff_virtually_abelian
