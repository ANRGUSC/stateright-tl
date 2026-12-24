import Lasso
open Lasso

abbrev Tags := Std.HashSet String
abbrev Row := Tags × Array (LStep String Nat)

def readGraph (path : String) : IO (List Nat × Array Row) := do
  let f ← IO.FS.Handle.mk path .read
  let init := (← f.getLine).trimAscii.toString.splitOn " " |>.map String.toNat!
  let mut rows : Array Row := #[]
  repeat
    let line ← f.getLine
    if line.isEmpty then break
    let nums := line.trimAscii.toString.splitOn " " |>.map String.toNat!
    let bits := nums.head!
    let mut tags : Tags := ∅
    if bits % 2 == 1 then tags := tags.insert "p"
    if bits / 2 % 2 == 1 then tags := tags.insert "q"
    let mut edges : Array (LStep String Nat) := #[]
    for code in nums.drop 1 do
      let taken := code % 2 == 1
      if taken then tags := tags.insert "enabled"
      edges := edges.push ((if taken then {"taken"} else ∅), code / 2)
    if edges.isEmpty then throw (IO.userError "missing successor")
    rows := rows.push (tags, edges)
  return (init, rows)

def main (args : List String) : IO Unit := do
  let clock ← IO.monoNanosNow
  let (init, rows) ← readGraph args.head!
  let read ← IO.monoNanosNow
  IO.println s!"STAGE,parse,{(read - clock).toFloat / 1e6}"
  let p : Formula String := .atom "p"
  let q : Formula String := .atom "q"
  let enabled : Formula String := .atom "enabled"
  let taken : Formula String := .atom "taken"
  let weak : Formula String := .implies (.eventually (.always enabled)) (.always (.eventually taken))
  let strong : Formula String := .implies (.always (.eventually enabled)) (.always (.eventually taken))
  let props : Array (Formula String) := #[
    .eventually p, .always p, .always (.eventually q), .eventually (.always q),
    .always (.implies q (.eventually p)), .until q p, .next q,
    .always (.implies p (.next p)), .eventually (.and p q)]
  for h : i in [:props.size] do
    for j in [:3] do
      let prop := props[i]
      let goal := if j == 0 then prop else Formula.implies (if j == 1 then weak else strong) prop
      let start ← IO.monoNanosNow
      let answer := modelCheckFair goal init (fun v => rows[v]!.2) (fun v => rows[v]!.1)
      let verdict := match answer with
        | .empty _ => "V"
        | .nonEmpty _ _ => "X"
      let stop ← IO.monoNanosNow
      IO.println s!"CASE,{rows.size},{i},{j},{verdict},{stop-start}"
      (← IO.getStdout).flush
