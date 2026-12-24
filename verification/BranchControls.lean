import BranchCTL
open BranchCTL
def graph : Graph 3 := fun s =>
  if s == 0 then [0,1,1] else if s == 1 then [2] else [2]
def good : Label 3 := fun s => s == 2
def allStates : Label 3 := fun _ => true
def midOrGoal : Label 3 := fun s => s != 0
def rk : Fin 3 → Nat := fun s => 2 - s.val
example : checkUntil graph false allStates good allStates rk = true := by decide
example : checkUntil graph true allStates good midOrGoal rk = true := by decide
example : checkUntil graph true allStates good allStates rk = false := by decide
example : checkUntil graph false allStates good midOrGoal rk = false := by decide
example : checkLabels graph (.until true (.atom allStates) (.atom good)) midOrGoal = true := by decide
example : checkLabels graph (.until false (.atom allStates) (.atom good)) allStates = true := by decide
example : checkLabels graph (.globally true (.until false (.atom allStates) (.atom good))) allStates = true := by decide
example : checkLabels graph (.globally false (.neg (.atom good))) (fun s => s == 0) = true := by decide
