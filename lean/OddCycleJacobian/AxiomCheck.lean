import OddCycleJacobian

/-!
Prints the statements of the main theorems and the axioms they depend on.
Run with `lake env lean OddCycleJacobian/AxiomCheck.lean`.
-/

open OddCycleJacobian

#check @jacobian_det_ne_zero
#print axioms jacobian_det_ne_zero

#check @isBasisPair_iff
#print axioms isBasisPair_iff

#check @rightKernelTrivial_top
#print axioms rightKernelTrivial_top

#check @isBasisPair_cycleGraph_iff
#print axioms isBasisPair_cycleGraph_iff
