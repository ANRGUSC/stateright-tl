import Proofs.Main
/-! Prints what the theorems depend on. `../check.sh` compares the output with
`audit.expected`, so a new axiom, `sorry` or compiler evaluation fails the check. -/
open kernel.kernel

#print axioms verified_sound
#print axioms violated_genuine
#print axioms infeasible_sound
#print axioms verified_not_vacuous
#print axioms check_total
#print axioms invalid_malformed
#print axioms components_spec
#print axioms check
