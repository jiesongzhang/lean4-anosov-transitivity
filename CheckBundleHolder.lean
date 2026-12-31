import OneSided.BundleHolder

-- A contracting inequality estimates the unstable part of transported stable vectors.
#print axioms OneSided.BundleHolder.recurrence
#print axioms OneSided.BundleHolder.uniform_carry
#print axioms OneSided.BundleHolder.proj_bound
#print axioms OneSided.BundleHolder.cross_step
#print axioms OneSided.BundleHolder.stable_angle
#print axioms OneSided.BundleHolder.projector_holder

-- Local normalization, both subspaces and constancy of their dimensions.
#print axioms OneSided.BundleHolder.metric_holder
#print axioms OneSided.BundleHolder.square_root
#print axioms OneSided.BundleHolder.normalize
#print axioms OneSided.BundleHolder.columns
#print axioms OneSided.BundleHolder.frame
#print axioms OneSided.AnosovSplitting.constant_ranks
#print axioms OneSided.AnosovSplitting.holder_and_adapted

-- The geometric input is discharged and only the growth theorem remains a parameter.
#print axioms OneSided.AnosovSplitting.localCharts
#print axioms OneSided.AnosovSplitting.smooth_classification_criterion
#print axioms OneSided.AnosovSplitting.smooth_paper_classification
