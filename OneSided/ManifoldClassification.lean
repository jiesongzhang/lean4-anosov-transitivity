module

public import OneSided.ManifoldStatement
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.Metrizable.Uniformity
import OneSided.DirectDistortion
import OneSided.RootCount
import OneSided.ClosedClassification

/-!
# From a compact Hausdorff manifold to the explicit torus covering

No distance on the base is part of the statement. Metrizability follows
from the atlas, compactness and the Hausdorff hypothesis. The argument
only uses this choice inside the proof.
-/

public section
open Manifold Bundle Function Filter Topology
namespace OneSided

theorem manifoldTheorem : ManifoldStatement := by
  intro W H M _ _ _ _ I _ _ _ _ _ _ _ _ _ f S U split stable unstable bounds rank rate
  have : SecondCountableTopology H := I.secondCountableTopology
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact H M
  let : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  have A : AnosovSplitting I f.toHomeomorph S U := ⟨split,stable,unstable,bounds⟩
  have hf : ContMDiff I I 2 f.toHomeomorph := f.contMDiff
  have hi : ContMDiff I I 2 f.toHomeomorph.symm := f.symm.contMDiff
  have hrate := (A.direct_equation11_iff (hf.mdifferentiable (by norm_num))
    (hi.mdifferentiable (by norm_num))).mp rate
  obtain ⟨hm,Δ,_,r,h0,h1,⟨C⟩⟩ := A.theoremA hf hi rank hrate
  obtain ⟨B,hT,hz⟩ := C.integer_spectrum
  exact ⟨fun O P ho o hP p ↦ eventually_atTop.mp (hm O P ho o hP p),
    Δ,inferInstance,C.action,B,r,C.toral,C.project,C.finite,C.free,C.affine,h0,h1,hz,
    A.model_root_count (COneHolder.of_two hf) (hi.mdifferentiable (by norm_num)) C B hT,hT,
    C.isCovering,C.surjective,C.degree,C.fibres,C.intertwines⟩

end OneSided
