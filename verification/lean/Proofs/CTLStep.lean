import Proofs.Main

/-!
A scalar interface to the extracted CTL worklist transitions. Failure to
represent an input or obtain a result never decodes to a successful update.
-/
namespace CTLStep
open Aeneas Aeneas.Std Result

abbrev limit := Usize.max

def word (x : Nat) (h : x ≤ limit) : Usize :=
  UScalar.ofNatCore x (by
    have hp : 0 < 2 ^ UScalarTy.Usize.numBits := Nat.two_pow_pos _
    simp only [limit, Usize.max, Usize.numBits] at h
    omega)

theorem word_val (x : Nat) (h : x ≤ limit) : (word x h).val = x :=
  UScalar.ofNatCore_val_eq _

inductive Change where
  | skip
  | wait (remaining : Nat)
  | push (order : Nat)

def decode : kernel.ctl_step.Update → Change
  | .Skip => .skip
  | .Wait k => .wait k.val
  | .Push k => .push k.val

def output {α β : Type} (view : α → β) (r : Result α) : Option β :=
  match r.match with
  | .ok x => some (view x)
  | .vis _ _ => none
  | .div => none

theorem output_ok {α β : Type} (view : α → β) (x : α) :
    output view (ok x) = some (view x) := by
  simp only [output, Result.match.ok]

theorem bind_return {α β : Type} (v : α) (f : α → Result β) :
    (ok v >>= f) = f v := Aeneas.Std.bind_tc_ok v f

def threshold (all : Bool) (degree : Nat) : Option Nat :=
  if h : degree ≤ limit then
    output (fun k => k.val) (kernel.ctl_step.threshold all (word degree h))
  else none

def execute (marked allowed : Bool) (needed discovery : Nat) : Option Change :=
  if h : needed ≤ limit ∧ discovery ≤ limit then
    output decode (kernel.ctl_step.tick marked allowed (word needed h.1) (word discovery h.2))
  else none

theorem threshold_eq (all : Bool) (degree : Nat) (fit : degree ≤ limit) :
    threshold all degree = some (if all then degree else 1) := by
  unfold threshold
  rw [dite_eq_left fit]
  cases all <;> simp only [kernel.ctl_step.threshold, Bool.false_eq_true, ↓reduceIte, output_ok, word_val] <;> rfl

theorem execute_eq (marked allowed : Bool) (needed discovery : Nat)
    (hn : needed ≤ limit) (hd : discovery ≤ limit)
    (safe : marked = false → allowed = true → 0 < needed ∧ discovery < limit) :
    execute marked allowed needed discovery =
      some (if marked || !allowed then .skip else
        if needed - 1 = 0 then .push (discovery + 1) else .wait (needed - 1)) := by
  unfold execute
  rw [dite_eq_left (And.intro hn hd)]
  cases marked <;> cases allowed
  · exact output_ok decode .Skip
  · obtain ⟨pos, lt⟩ := safe rfl rfl
    have hsub : (1#usize).val ≤ (word needed hn).val := by
      rw [word_val]
      exact pos
    obtain ⟨k, sub, val, _⟩ := kernel.kernel.spec_ok_exists (Usize.sub_spec hsub)
    have hk : k.val = needed - 1 := by simpa [word_val] using val
    have hadd : (word discovery hd).val + (1#usize).val ≤ Usize.max := by
      rw [word_val]
      exact lt
    obtain ⟨j, add, jval⟩ := kernel.kernel.spec_ok_exists (Usize.add_spec hadd)
    have hj : j.val = discovery + 1 := by simpa [word_val] using jval
    change output decode (do
      let k ← word needed hn - 1#usize
      if k = 0#usize then
        let j ← word discovery hd + 1#usize
        ok (kernel.ctl_step.Update.Push j)
      else ok (kernel.ctl_step.Update.Wait k)) =
        some (if needed - 1 = 0 then .push (discovery + 1) else .wait (needed - 1))
    rw [sub, bind_return]
    change output decode (if k = 0#usize then (do
        let j ← word discovery hd + 1#usize
        ok (kernel.ctl_step.Update.Push j))
      else ok (kernel.ctl_step.Update.Wait k)) = _
    by_cases hz : k = 0#usize
    · have hzero : needed - 1 = 0 := hk.symm.trans (congrArg UScalar.val hz)
      rw [ite_eq_left hz, add, bind_return, output_ok, ite_eq_left hzero]
      exact congrArg (fun x => some (Change.push x)) hj
    · have hne : needed - 1 ≠ 0 := by
        rw [← hk]
        exact fun h => hz (UScalar.eq_of_val_eq h)
      rw [ite_eq_right hz, output_ok, ite_eq_right hne]
      exact congrArg (fun x => some (Change.wait x)) hk
  · exact output_ok decode .Skip
  · exact output_ok decode .Skip

end CTLStep
