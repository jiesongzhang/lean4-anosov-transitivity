module

import OneSided.GromovGrowth

/- The group proof itself and its dependencies are checked by the raw
declaration audit and the kernel pass. Here Lean reports the exact
signature and axioms visible to consumers of the dynamics library. -/
#print OneSided.PolynomialGrowth
#check OneSided.PolynomialGrowth.virtuallyNilpotent
#print axioms OneSided.PolynomialGrowth.virtuallyNilpotent
#print axioms OneSided.growthTheorem
