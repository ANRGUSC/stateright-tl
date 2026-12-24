import Proofs
/-! Prints each main theorem and the axioms it depends on. `../check.sh` compares
the output with `audit.expected`. A new axiom, `sorry`, compiler evaluation or
changed statement fails the check. The definitions in `Proofs/Spec.lean` still
need reading. -/
open kernel.kernel

#check @verified_sound
#print axioms verified_sound
#check @violated_genuine
#print axioms violated_genuine
#check @infeasible_sound
#print axioms infeasible_sound
#check @verified_not_vacuous
#print axioms verified_not_vacuous
#check @check_total
#print axioms check_total
#check @invalid_malformed
#print axioms invalid_malformed
#check @refute_verified_sound
#print axioms refute_verified_sound
#check @refute_violated_genuine
#print axioms refute_violated_genuine
#check @feasible_infeasible_sound
#print axioms feasible_infeasible_sound
#check @feasible_witness_sound
#print axioms feasible_witness_sound
#check @represents_graph
#print axioms represents_graph
#check @represents_fairness
#print axioms represents_fairness
#check @denotes_exists
#print axioms denotes_exists
#check @components_spec
#print axioms components_spec
#print axioms check
