import DeltaNovikov.MainTheorem
import DeltaNovikov.Counterexamples

/-!
# Axiom audit

The following commands print the axiom dependencies of the main theorem, the three
branch constructions, and the three counterexamples.  The expected dependencies are a
subset of `propext`, `Classical.choice`, and `Quot.sound`.
-/

#print axioms DeltaNovikov.main_characterization
#print axioms DeltaNovikov.branch1_special
#print axioms DeltaNovikov.branch2_special
#print axioms DeltaNovikov.branch3_special
#print axioms DeltaNovikov.N04_not_special
#print axioms DeltaNovikov.A06_not_special
#print axioms DeltaNovikov.M_delta_not_special
#print axioms DeltaNovikov.N04_in_V0
#print axioms DeltaNovikov.A06_comm_assoc_nilp4
#print axioms DeltaNovikov.M_delta_nilp4
#print axioms DeltaNovikov.M_delta_not_left_two_comm
