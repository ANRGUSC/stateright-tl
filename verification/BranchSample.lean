import BranchWorklist
import Example

/-! Compare actual Rust ranks to the explicit worklist simulation.
The example has two states, a retry loop and a completed success state. -/
open CTLInstance BranchCTL
def reaches := Worklist.solve g false x0 x1
def inevitable := Worklist.solve g true x4 x1

example : (List.finRange 2).map reaches.rank = (List.finRange 2).map r2 := by decide
example : (List.finRange 2).map inevitable.rank = (List.finRange 2).map r5 := by decide
example : (List.finRange 2).map reaches.result = (List.finRange 2).map x2 := by decide
example : (List.finRange 2).map inevitable.result = (List.finRange 2).map x5 := by decide
