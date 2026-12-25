import BranchWorklist
import Proofs.CTLStep

/-!
First prove the translated scalar decisions against the mathematical
machine using a bounded interpreter. Then prove the translated Rust
predecessor and stack loops directly by induction. The backing arrays,
stack, row iterators and cancellation hook must satisfy StorageSpec.
Initialization and reverse graph construction remain host obligations.
-/
namespace CTLBridge
open BranchCTL BranchCTL.Worklist
variable {n : Nat}

def start (g : Graph n) (all : Bool) (b : Label n) : Option (Machine n) :=
  let counts := fun i => CTLStep.threshold all (g i).length
  if (List.finRange n).all (fun i => (counts i).isSome) then
    some ⟨b, fun _ => 0, ((List.finRange n).filter b).reverse, fun i => (counts i).getD 0, 0⟩
  else none

def edge (a : Label n) (x : Machine n) (i : Fin n) : Option (Machine n) := do
  let action ← CTLStep.execute (x.result i) (a i) (x.needed i) x.discovery
  match action with
  | .skip => return x
  | .wait k => return {x with needed := put x.needed i k}
  | .push order => return ⟨put x.result i true, put x.rank i order, i :: x.work,
      put x.needed i 0, order⟩

def drive (rev : Graph n) (a : Label n) : Nat → Machine n → Option (Machine n)
  | 0, x => if x.work.isEmpty then some x else none
  | fuel+1, x => do
    match x.work with
    | [] => return x
    | i :: tail =>
      let y ← (rev i).foldlM (edge a) {x with work := tail}
      drive rev a fuel y

def solve (g rev : Graph n) (all : Bool) (a b : Label n) : Option (Machine n) := do
  let x ← start g all b
  drive rev a n x

/-- Discovery counts only new marks. Initial goals carry rank zero. -/
structure Fits (x : Machine n) : Prop where
  count : x.discovery ≤ ((List.finRange n).filter x.result).length
  counters : ∀ i, x.needed i ≤ CTLStep.limit

theorem start_exact (g : Graph n) (all : Bool) (b : Label n)
    (degree : ∀ i, (g i).length ≤ CTLStep.limit) :
    start g all b = some (init g all b) := by
  have eq : (fun i => CTLStep.threshold all (g i).length) =
      (fun i => some (threshold g all i)) := by
    funext i
    exact CTLStep.threshold_eq _ _ (degree i)
  unfold start
  rw [eq]
  simp [init]

theorem init_fits (g : Graph n) (all : Bool) (b : Label n) (total : Total g)
    (degree : ∀ i, (g i).length ≤ CTLStep.limit) : Fits (init g all b) := by
  refine ⟨Nat.zero_le _, ?_⟩
  intro i
  cases all
  · exact Nat.le_trans (List.length_pos_iff_exists_mem.mpr (total i)) (degree i)
  · exact degree i

private theorem new_mark (p : Label n) (i : Fin n) (h : p i = false) (xs : List (Fin n)) :
    (xs.filter (put p i true)).length = (xs.filter p).length + xs.count i := by
  induction xs with
  | nil => simp
  | cons j xs ih =>
    by_cases e : j = i
    · subst j
      simp [put, h, ih, Nat.add_assoc]
    · rw [List.filter_cons, List.filter_cons, List.count_cons_of_ne e]
      have eq : put p i true j = p j := by simp [put, e]
      rw [eq]
      cases p j <;> simp [ih, Nat.add_right_comm]

theorem tick_fits (x : Machine n) (a : Label n) (i : Fin n) (fit : Fits x) :
    Fits (tick a x i) := by
  unfold tick
  split
  · exact fit
  · rename_i used
    have hn : x.result i = false := by
      cases e : x.result i <;> simp_all only [Bool.true_or, Bool.false_or, not_true_eq_false]
    split
    · constructor
      · unfold push
        simp only [new_mark x.result i hn]
        exact Nat.add_le_add fit.count (List.count_pos_iff.mpr (List.mem_finRange i))
      · intro j
        by_cases h : j = i
        · simp [push, put, h]
        · simpa [push, put, h] using fit.counters j
    · refine ⟨fit.count, ?_⟩
      intro j
      change put x.needed i (x.needed i - 1) j ≤ CTLStep.limit
      by_cases h : j = i
      · simpa [put, h] using Nat.le_trans (Nat.sub_le (x.needed i) 1) (fit.counters i)
      · simpa [put, h] using fit.counters j

variable {g rev : Graph n} {all : Bool} {a b : Label n} {x : Machine n}

/-- The false bit leaves space for a discovery, even when the number of
vertices equals the largest machine integer. The reverse multiplicity
invariant ensures the decrement cannot underflow. -/
theorem edge_exact {i : Fin n} {rest : List (Fin n)}
    (size : n ≤ CTLStep.limit) (h : Inv g all a b x (i :: rest)) (fit : Fits x) :
    edge a x i = some (tick a x i) := by
  have upper := List.length_filter_le x.result (List.finRange n)
  have bound := fit.count
  have safe (hn : x.result i = false) (guard : a i = true) :
      0 < x.needed i ∧ x.discovery < CTLStep.limit := by
    have ne : ((List.finRange n).filter x.result).length ≠ (List.finRange n).length := by
      intro eq
      have yes := List.length_filter_eq_length_iff.mp eq i (List.mem_finRange i)
      simp [hn] at yes
    exact ⟨(h.counter i hn guard).1, by rw [List.length_finRange] at ne upper; omega⟩
  have le : x.discovery ≤ CTLStep.limit := by rw [List.length_finRange] at upper; omega
  unfold edge tick
  rw [CTLStep.execute_eq _ _ _ _ (fit.counters i) le safe]
  split
  · rfl
  · split <;> rfl

theorem scan_exact {rest : List (Fin n)} (size : n ≤ CTLStep.limit)
    (h : Inv g all a b x rest) (fit : Fits x) :
    rest.foldlM (edge a) x = some (rest.foldl (tick a) x) ∧
    Fits (rest.foldl (tick a) x) := by
  induction rest generalizing x with
  | nil => exact ⟨rfl, fit⟩
  | cons i rest ih =>
    rw [List.foldlM_cons, List.foldl_cons, edge_exact size h fit]
    exact ih (tick_ok h).1 (tick_fits x a i fit)

theorem drive_exact (size : n ≤ CTLStep.limit) (hr : Inverse g rev)
    (h : Inv g all a b x []) (fit : Fits x) (fuel : Nat)
    (enough : n ≤ progress x + fuel) :
    drive rev a fuel x = some (run rev a fuel x) := by
  induction fuel generalizing x with
  | zero =>
    have empty := (finishes hr h 0 enough).2
    change x.work = [] at empty
    simp [drive, run, empty]
  | succ fuel ih =>
    rw [drive, run]
    cases hw : x.work with
    | nil => rfl
    | cons t tail =>
      obtain ⟨next, lt⟩ := pop_ok hr h hw
      obtain ⟨after, eq⟩ := scan_ok next
      obtain ⟨act, fit'⟩ := scan_exact size next ⟨fit.count, fit.counters⟩
      simp only [act, Option.bind_some, Option.bind_eq_bind]
      exact ih after fit' (by omega)

/-- Fully evaluated machine, including all ranks, agrees with the worklist
for every ordering of the reverse edges with the right multiplicities. -/
theorem solve_exact (g rev : Graph n) (total : Total g) (hr : Inverse g rev)
    (size : n ≤ CTLStep.limit) (degree : ∀ i, (g i).length ≤ CTLStep.limit)
    (all : Bool) (a b : Label n) :
    solve g rev all a b = some (run rev a n (init g all b)) := by
  unfold solve
  rw [start_exact _ _ _ degree]
  exact drive_exact size hr (init_ok g total all a b) (init_fits g all b total degree) n (by omega)

theorem solve_correct (g rev : Graph n) (total : Total g) (hr : Inverse g rev)
    (size : n ≤ CTLStep.limit) (degree : ∀ i, (g i).length ≤ CTLStep.limit)
    (all : Bool) (a b : Label n) :
    ∃ y, solve g rev all a b = some y ∧ y.work = [] ∧
      checkUntil g all a b y.result y.rank = true ∧
      ∀ s, y.result s = true ↔ Until g all (fun t => a t = true) (fun t => b t = true) s := by
  obtain ⟨h, empty⟩ := finishes hr (init_ok g total all a b) n (by omega)
  have ok := checked h empty
  exact ⟨_, solve_exact g rev total hr size degree all a b, empty, ok,
    checkUntil_sound _ _ _ _ _ _ ok⟩

section Extracted
open Aeneas Aeneas.Std Result
variable {S : Type} {ops : kernel.ctl_step.Storage S}
  {Stopped : S → Prop} {Rep : S → Machine n → List (Fin n) → Prop}

/-- Local obligations of the backing storage. Rep tracks the unconsumed
tail of the current reverse row as well as the machine. -/
structure StorageSpec (ops : kernel.ctl_step.Storage S) (rev : Graph n)
    (a : Label n) (Stopped : S → Prop) (Rep : S → Machine n → List (Fin n) → Prop) : Prop where
  empty : ∀ {s x}, Rep s x [] → x.work = [] →
    ∃ t, ops.pop s = ok (false, t) ∧ Rep t x []
  pop : ∀ {s x i tail}, Rep s x [] → x.work = i :: tail →
    ∃ t, ops.pop s = ok (true, t) ∧ Rep t {x with work := tail} (rev i)
  poll : ∀ {s x row}, Rep s x row →
    ∃ go t, ops.poll s = ok (go, t) ∧ (go = false → Stopped t) ∧ (go = true → Rep t x row)
  done : ∀ {s x}, Rep s x [] →
    ∃ t, ops.predecessor s = ok (none, t) ∧ Rep t x []
  next : ∀ {s x i row}, Rep s x (i :: row) →
    ∃ j t, ops.predecessor s = ok (some j, t) ∧ j.val = i.val ∧ Rep t x row
  read : ∀ {s x row} (i : Fin n) (j : Usize), Rep s x row → j.val = i.val →
    ∀ (hn : x.needed i ≤ CTLStep.limit) (hd : x.discovery ≤ CTLStep.limit),
    ops.read s j = ok (x.result i, a i, CTLStep.word _ hn, CTLStep.word _ hd)
  wait : ∀ {s x row} (i : Fin n) (j k : Usize), Rep s x row → j.val = i.val →
    ∃ t, ops.wait s j k = ok t ∧ Rep t {x with needed := put x.needed i k.val} row
  push : ∀ {s x row} (i : Fin n) (j k : Usize), Rep s x row → j.val = i.val →
    ∃ t, ops.push s j k = ok t ∧ Rep t
      ⟨put x.result i true, put x.rank i k.val, i :: x.work, put x.needed i 0, k.val⟩ row

def updated (x : Machine n) (i : Fin n) : kernel.ctl_step.Update → Machine n
  | .Skip => x
  | .Wait k => {x with needed := put x.needed i k.val}
  | .Push k => ⟨put x.result i true, put x.rank i k.val, i :: x.work, put x.needed i 0, k.val⟩

private theorem translated_tick {i : Fin n} {rest : List (Fin n)}
    (size : n ≤ CTLStep.limit) (h : Inv g all a b x (i :: rest)) (fit : Fits x)
    (hn : x.needed i ≤ CTLStep.limit) (hd : x.discovery ≤ CTLStep.limit) :
    ∃ u, kernel.ctl_step.tick (x.result i) (a i) (CTLStep.word _ hn) (CTLStep.word _ hd) = ok u ∧
      updated x i u = tick a x i := by
  have he := edge_exact size h fit
  unfold edge CTLStep.execute at he
  rw [dite_eq_left (And.intro hn hd)] at he
  generalize kernel.ctl_step.tick _ _ _ _ = r at he ⊢
  cases r with
  | ret u =>
    refine ⟨u, rfl, ?_⟩
    rw [CTLStep.output_ok] at he
    cases u <;> exact Option.some.inj he
  | vis _ _ => simp [CTLStep.output] at he
  | div => simp [CTLStep.output] at he

theorem rust_scan {row : List (Fin n)} {s : S}
    (spec : StorageSpec ops rev a Stopped Rep) (size : n ≤ CTLStep.limit)
    (h : Inv g all a b x row) (fit : Fits x) (rep : Rep s x row) :
    ∃ t, kernel.ctl_step.scan_loop ops s = ok t ∧ Rep t (row.foldl (tick a) x) [] := by
  induction row generalizing x s with
  | nil =>
    obtain ⟨t, next, rt⟩ := spec.done rep
    refine ⟨t, ?_, rt⟩
    unfold kernel.ctl_step.scan_loop
    simp only [next, bind_ok, uncurry_apply_pair]
  | cons i row ih =>
    obtain ⟨j, t, next, hj, rt⟩ := spec.next rep
    have hd : x.discovery ≤ CTLStep.limit := by
      have upper := List.length_filter_le x.result (List.finRange n)
      rw [List.length_finRange] at upper
      exact Nat.le_trans fit.count (Nat.le_trans upper size)
    have read := spec.read i j rt hj (fit.counters i) hd
    obtain ⟨u, stepEq, eq⟩ := translated_tick size h fit (fit.counters i) hd
    have cont := fun {z} (r : Rep z (updated x i u) row) =>
      ih (tick_ok h).1 (tick_fits x a i fit) (s := z) (eq ▸ r)
    unfold kernel.ctl_step.scan_loop
    simp only [next, bind_ok, uncurry_apply_pair, read, stepEq, List.foldl_cons]
    cases u with
    | Skip => exact cont rt
    | Wait k =>
      obtain ⟨z, waitEq, rz⟩ := spec.wait i j k rt hj
      simp only [waitEq, bind_ok]
      exact cont rz
    | Push k =>
      obtain ⟨z, pushEq, rz⟩ := spec.push i j k rt hj
      simp only [pushEq, bind_ok]
      exact cont rz

theorem rust_drive {s : S} (spec : StorageSpec ops rev a Stopped Rep)
    (size : n ≤ CTLStep.limit) (hr : Inverse g rev)
    (h : Inv g all a b x []) (fit : Fits x) (rep : Rep s x [])
    (fuel : Nat) (enough : n ≤ progress x + fuel) :
    ∃ go t, kernel.ctl_step.drive_loop ops s = ok (go,t) ∧ (go = false → Stopped t) ∧
      (go = true → Rep t (run rev a fuel x) []) := by
  induction fuel generalizing x s with
  | zero =>
    have empty := (finishes hr h 0 enough).2
    change x.work = [] at empty
    obtain ⟨t, pop, rt⟩ := spec.empty rep empty
    refine ⟨true, t, ?_, by simp, fun _ => rt⟩
    unfold kernel.ctl_step.drive_loop
    simp only [pop, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
  | succ fuel ih =>
    rw [run]
    unfold kernel.ctl_step.drive_loop
    cases hw : x.work with
    | nil =>
      obtain ⟨t, pop, rt⟩ := spec.empty rep hw
      refine ⟨true, t, ?_, by simp, fun _ => rt⟩
      simp only [pop, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    | cons i tail =>
      obtain ⟨next, lt⟩ := pop_ok hr h hw
      obtain ⟨after, eq⟩ := scan_ok next
      obtain ⟨t, pop, rt⟩ := spec.pop rep hw
      obtain ⟨go, y, poll, stop, ry⟩ := spec.poll rt
      simp only [pop, bind_ok, uncurry_apply_pair, poll, ↓reduceIte]
      cases go with
      | false => exact ⟨false, y, by simp, stop, by simp⟩
      | true =>
        have fit' : Fits {x with work := tail} := ⟨fit.count, fit.counters⟩
        obtain ⟨z, scan, rz⟩ := rust_scan spec size next fit' (ry rfl)
        have fz := (scan_exact size next fit').2
        simp only [↓reduceIte, kernel.ctl_step.scan, scan, bind_ok]
        exact ih after fz rz (by omega)

theorem rust_correct {s : S} (spec : StorageSpec ops rev a Stopped Rep)
    (total : Total g) (hr : Inverse g rev) (size : n ≤ CTLStep.limit)
    (degree : ∀ i, (g i).length ≤ CTLStep.limit)
    (rep : Rep s (init g all b) []) :
    ∃ go t, kernel.ctl_step.drive ops s = ok (go,t) ∧ (go = false → Stopped t) ∧
      (go = true → ∃ y, Rep t y [] ∧ y.work = [] ∧
        checkUntil g all a b y.result y.rank = true ∧
        ∀ i, y.result i = true ↔ Until g all (fun j => a j = true) (fun j => b j = true) i) := by
  obtain ⟨go, t, result, stop, done⟩ := rust_drive spec size hr (init_ok g total all a b)
    (init_fits g all b total degree) rep n (by omega)
  obtain ⟨h, empty⟩ := finishes hr (init_ok g total all a b) n (by omega)
  have cert := checked h empty
  exact ⟨go, t, result, stop, fun success => ⟨_, done success, empty, cert,
    checkUntil_sound _ _ _ _ _ _ cert⟩⟩
end Extracted

#print axioms start_exact
#print axioms edge_exact
#print axioms scan_exact
#print axioms drive_exact
#print axioms solve_exact
#print axioms solve_correct
#print axioms rust_scan
#print axioms rust_drive
#print axioms rust_correct

end CTLBridge
