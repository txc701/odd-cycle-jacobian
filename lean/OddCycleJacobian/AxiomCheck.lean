import OddCycleJacobian.Main

/-!
Prints the statement of the main theorem and the axioms it depends on.
Run with `lake env lean OddCycleJacobian/AxiomCheck.lean`.
-/

open OddCycleJacobian

#check @jacobian_det_ne_zero
#print axioms jacobian_det_ne_zero
