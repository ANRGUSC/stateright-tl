-- Independent spec for the bounded two-participant protocol.
-- Six base-four digits, least significant first. Each digit is a two-node mask.
open Certificate
namespace Commit
def votes (s : Nat) := s % 4
def received (s : Nat) := s / 4 % 4
def notified (s : Nat) := s / 16 % 4
def lost (s : Nat) := s / 64 % 4
def commits (s : Nat) := s / 256 % 4
def recorded (s : Nat) := s / 1024 % 4

def send (loss : Bool) (s b : Nat) : List Nat :=
  if received s ≠ 3 then
    if (received s &&& b) = 0 then [s + 4*b + 1024*(votes s &&& b)] else []
  else if ((notified s ||| lost s) &&& b) ≠ 0 then []
  else
    let t := s + 16*b + (if recorded s = 3 then 256*b else 0)
    if loss && lost s == 0 then [t,s + 64*b] else [t]

def model (loss : Bool) : M where
  roots := [0,1,2,3]
  succ := fun s => send loss s 1 ++ send loss s 2
  safe := fun s => recorded s == (votes s &&& received s) &&
    commits s == (if votes s = 3 then notified s else 0)
  goal := fun s => notified s == 3

def matchesRows (m : M) (roots : List Nat) (rows : List (Nat × List Nat)) : Bool :=
  roots == m.roots && rows.all fun (s,ts) => ts == m.succ s

-- Produce a concrete fair completed execution to exclude vacuity.
def exampleRun (i : Nat) : Nat := [0,4,12,28][i]?.getD 60
theorem feasible : Run (model false) exampleRun ∧ Service (model false) exampleRun := by
  have idle (n : Nat) : exampleRun (n+4) = 60 := by
    simp [exampleRun, List.getElem?_eq_none]
  have valid (i : Nat) : exampleRun (i+1) ∈ (model false).succ (exampleRun i) ∨
      ((model false).succ (exampleRun i) = [] ∧ exampleRun (i+1) = exampleRun i) := by
    match i with
    | 0 | 1 | 2 | 3 => decide
    | n+4 =>
      rw [idle n, show n+4+1=n+1+4 by omega, idle (n+1)]
      decide
  refine ⟨⟨by decide,fun i => (valid i).elim Or.inr (fun h => Or.inl h.2)⟩,?_⟩
  intro i en
  exact ⟨i, Nat.le_refl _,(valid i).resolve_right (fun h => en i (Nat.le_refl _) h.1)⟩
end Commit
