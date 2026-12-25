/-
  The part of the worker that answers a query, with its proofs.

  Rust exports a graph (roots, rows of numbered outgoing steps) and one bit column per predicate. `run`
  hands both to Lasso's `modelCheckFairRoutedOfStep`. The theorems at the end discharge that entry point's
  side conditions and read its answer back in terms of the exported graph:

  - `verified_sound`: an `.empty` answer means every fair path of the exported graph satisfies the property
  - `infeasible_sound`: an `.empty` answer to the feasibility query means no path is fair
  - `violated_sound`: a `.nonEmpty` answer means some fair path violates the property

  They say nothing about the decoding in `Main.lean`, about Rust, or about the model behind the graph.

  Parallel steps. Lasso reports a counterexample as a sequence of states, which cannot tell two steps with the
  same endpoints apart, and the run it proves to exist may alternate between them. So parallel steps that a query can
  distinguish lead to different clones of their target. A clone has the row and the labels of the state it copies.
  One step stays one step, so `X` is unaffected, and two consecutive states determine the labels of the step. The
  proofs hold for any choice of clones that passes `Raw.check`.
-/
import Lasso
open Lasso

namespace StaterightLasso

/-! ## Atoms

State columns are even atoms and step columns odd ones, so the two namespaces cannot meet. -/

abbrev Atom := Nat
def stateAtom (c : Nat) : Atom := 2 * c
def stepAtom (c : Nat) : Atom := 2 * c + 1
/-- The classification `modelCheckFairRoutedOfStep` asks for: can a step contribute this atom? -/
def isStep (a : Atom) : Bool := a % 2 == 1

/-- One bit per state or per step. -/
abbrev Column := ByteArray
def Column.bit (c : Column) (i : Nat) : Bool := (c.get! (i / 8)).toNat.testBit (i % 8)

/-! ## The exported graph -/

/-- Rows are concatenated: the steps of state `s` are numbered `offset s` to `offset (s + 1) - 1`. -/
structure Raw where
  states : Nat
  roots : List Nat
  offsets : Array Nat
  targets : Array Nat
  /-- The target of each step, or the clone of it that this step leads to. -/
  lifted : Array Nat
  /-- The state each clone copies. Clones are numbered from `states`. -/
  clones : Array Nat
  /-- Whether some row has two steps with the same target. Only the speed depends on it. -/
  parallel : Bool

namespace Raw
variable (g : Raw)
def offset (s : Nat) : Nat := g.offsets.getD s 0
def degree (s : Nat) : Nat := g.offset (s + 1) - g.offset s
def target (e : Nat) : Nat := g.targets.getD e 0
def lift (e : Nat) : Nat := g.lifted.getD e 0
def size : Nat := g.states + g.clones.size
def base (u : Nat) : Nat := if u < g.states then u else g.clones.getD (u - g.states) 0

structure Valid : Prop where
  roots : ∀ r ∈ g.roots, r < g.states
  rows : ∀ s, s < g.states → g.offset s < g.offset (s + 1) ∧ g.offset (s + 1) ≤ g.targets.size
  bases : ∀ u, u < g.size → g.base u < g.states
  steps : ∀ e, e < g.targets.size → g.target e < g.states ∧ g.lift e < g.size ∧ g.base (g.lift e) = g.target e
end Raw

/-- `p` on everything below `n`, in constant stack space. -/
def allBelow (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => if p n then allBelow p n else false

theorem allBelow_spec {p : Nat → Bool} {n : Nat} (h : allBelow p n = true) : ∀ i, i < n → p i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    unfold allBelow at h
    split at h
    · rename_i hp
      intro i hi
      by_cases hin : i = n
      · exact hin ▸ hp
      · exact ih h i (by omega)
    · exact absurd h (by decide)

/-- Everything `Valid` asks, decided once when a graph is loaded. Nothing about how clones were chosen is assumed. -/
def Raw.check (g : Raw) : Bool :=
  g.roots.all (fun r => decide (r < g.states)) &&
  (allBelow (fun s => decide (g.offset s < g.offset (s + 1)) && decide (g.offset (s + 1) ≤ g.targets.size)) g.states &&
  (allBelow (fun u => decide (g.base u < g.states)) g.size &&
  allBelow (fun e => decide (g.target e < g.states) && (decide (g.lift e < g.size) && g.base (g.lift e) == g.target e))
    g.targets.size))

theorem Raw.valid_of_check {g : Raw} (h : g.check = true) : g.Valid := by
  simp only [Raw.check, Bool.and_eq_true] at h
  obtain ⟨hr, hs, hb, he⟩ := h
  refine ⟨fun r hr' => ?_, fun s hs' => ?_, fun u hu => ?_, fun e he' => ?_⟩
  · simpa using List.all_eq_true.mp hr r hr'
  · simpa using allBelow_spec hs s hs'
  · simpa using allBelow_spec hb u hu
  · simpa using allBelow_spec he e he'

abbrev Graph := { g : Raw // g.Valid }

/-! ## Letters -/

/-- The atoms of the columns set in a bit pattern. -/
def letterOf (atom : Nat → Atom) (n p : Nat) : Std.HashSet Atom :=
  (List.range n).foldl (fun l c => if p.testBit c then l.insert (atom c) else l) ∅

theorem mem_letterOf {atom : Nat → Atom} {n p : Nat} {a : Atom} :
    a ∈ letterOf atom n p ↔ ∃ c, c < n ∧ p.testBit c = true ∧ atom c = a := by
  unfold letterOf
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    constructor
    · intro h
      split at h
      · rename_i hb
        rcases Std.HashSet.mem_insert.mp h with h | h
        · exact ⟨n, by omega, hb, by simpa using h⟩
        · obtain ⟨c, hc, hb, rfl⟩ := ih.mp h
          exact ⟨c, by omega, hb, rfl⟩
      · obtain ⟨c, hc, hb, rfl⟩ := ih.mp h
        exact ⟨c, by omega, hb, rfl⟩
    · rintro ⟨c, hc, hb, rfl⟩
      by_cases hcn : c = n
      · subst hcn
        simp [hb]
      · have := ih.mpr ⟨c, by omega, hb, rfl⟩
        split
        · exact Std.HashSet.mem_insert.mpr (Or.inr this)
        · exact this

/-- Columns with the letters of the first patterns, which are all of them if the columns are few. -/
structure Labels where
  atom : Nat → Atom
  columns : List Column
  table : Array (Std.HashSet Atom)
  table_eq : ∀ p (h : p < table.size), table[p] = letterOf atom columns.length p

/-- `count` is the number of places to label. Preparing more letters than that is a waste. -/
def Labels.of (atom : Nat → Atom) (columns : List Column) (count : Nat) : Labels where
  atom := atom
  columns := columns
  table := Array.ofFn (n := min (2 ^ min columns.length 10) count) fun p => letterOf atom columns.length p
  table_eq := by intro p h; simp

def pattern (i : Nat) : List Column → Nat
  | [] => 0
  | c :: cs => 2 * pattern i cs + (c.bit i).toNat

theorem testBit_pattern (i : Nat) (cs : List Column) (c : Nat) :
    (pattern i cs).testBit c = (cs[c]?.map (·.bit i)).getD false := by
  induction cs generalizing c with
  | nil => simp [pattern]
  | cons d ds ih =>
    cases c with
    | zero => cases h : d.bit i <;> simp [pattern, Nat.testBit_zero, h]
    | succ c =>
      have : (pattern i (d :: ds)) / 2 = pattern i ds := by
        cases h : d.bit i <;> (simp [pattern, h]; try omega)
      rw [Nat.testBit_succ, this, ih]; simp

def Labels.letter (l : Labels) (p : Nat) : Std.HashSet Atom :=
  if h : p < l.table.size then l.table[p] else letterOf l.atom l.columns.length p

def Labels.at (l : Labels) (i : Nat) : Std.HashSet Atom := l.letter (pattern i l.columns)

theorem Labels.mem_at {l : Labels} {i : Nat} {a : Atom} :
    a ∈ l.at i ↔ ∃ c, ∃ h : c < l.columns.length, l.columns[c].bit i = true ∧ l.atom c = a := by
  have : l.at i = letterOf l.atom l.columns.length (pattern i l.columns) := by
    unfold Labels.at Labels.letter
    split
    · exact l.table_eq _ _
    · rfl
  rw [this, mem_letterOf]
  constructor
  · rintro ⟨c, hc, hb, ha⟩
    rw [testBit_pattern, List.getElem?_eq_getElem hc] at hb
    exact ⟨c, hc, by simpa using hb, ha⟩
  · rintro ⟨c, hc, hb, ha⟩
    refine ⟨c, hc, ?_, ha⟩
    rw [testBit_pattern, List.getElem?_eq_getElem hc]
    simpa using hb

/-! ## The system handed to Lasso -/

structure Query where
  state : Labels
  step : Labels

/-- The columns of a query. State columns get even atoms and step columns odd ones. -/
def Query.of (g : Raw) (state step : List Column) : Query :=
  ⟨.of stateAtom state g.states, .of stepAtom step g.targets.size⟩

/-- The first of the numbers below `n` with each key. -/
def distinct (key : Nat → Nat × Nat) (n : Nat) : Std.HashSet (Nat × Nat) × Array Nat :=
  (List.range n).foldl (fun a k => if key k ∈ a.1 then a else (a.1.insert (key k), a.2.push k)) (∅, #[])

theorem distinct_spec (key : Nat → Nat × Nat) (n : Nat) :
    (∀ x, x ∈ (distinct key n).1 ↔ ∃ k, k < n ∧ key k = x) ∧ (∀ k ∈ (distinct key n).2, k < n) ∧
      ∀ k, k < n → ∃ j ∈ (distinct key n).2, key j = key k := by
  unfold distinct
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    generalize (List.range n).foldl _ _ = a at ih ⊢
    obtain ⟨hs, ho, hc⟩ := ih
    split
    · rename_i h
      obtain ⟨j, hj, hk⟩ := (hs _).mp h
      refine ⟨fun x => ⟨fun hx => ?_, ?_⟩, fun k hk => Nat.lt_succ_of_lt (ho k hk), fun k hk' => ?_⟩
      · obtain ⟨k, hk, e⟩ := (hs x).mp hx; exact ⟨k, by omega, e⟩
      · rintro ⟨k, hk', rfl⟩
        by_cases e : k = n
        · subst e; exact h
        · exact (hs _).mpr ⟨k, by omega, rfl⟩
      · by_cases e : k = n
        · subst e
          obtain ⟨i, hi, he⟩ := hc j hj
          exact ⟨i, hi, he.trans hk⟩
        · exact hc k (by omega)
    · refine ⟨fun x => ?_, fun k hk => ?_, fun k hk => ?_⟩
      · simp only [Std.HashSet.mem_insert, hs, beq_iff_eq]
        constructor
        · rintro (e | ⟨k, hk, e⟩)
          · exact ⟨n, by omega, e⟩
          · exact ⟨k, by omega, e⟩
        · rintro ⟨k, hk, e⟩
          by_cases h : k = n
          · subst h; exact .inl e
          · exact .inr ⟨k, by omega, e⟩
      · rcases Array.mem_push.mp hk with h | h
        · exact Nat.lt_succ_of_lt (ho k h)
        · omega
      · by_cases e : k = n
        · exact ⟨n, Array.mem_push.mpr (.inr rfl), by rw [e]⟩
        · obtain ⟨i, hi, he⟩ := hc k (by omega)
          exact ⟨i, Array.mem_push.mpr (.inl hi), he⟩

/-- The labelled steps of a row. If the graph has parallel steps, a long row lists those that this query cannot tell
apart only once, since Lasso takes quadratic time in equal ones. -/
def row (g : Raw) (q : Query) (s : Nat) : Array (LStep Atom Nat) :=
  let first := g.offset s
  let step := fun k => (q.step.at (first + k), g.lift (first + k))
  if g.parallel && 8 < g.degree s then
    (distinct (fun k => (pattern (first + k) q.step.columns, g.lift (first + k))) (g.degree s)).2.map step
  else Array.ofFn (n := g.degree s) fun k => step k

/-- The steps and labels of a state or clone. Ids outside the graph have no steps and are never reached. -/
def system (g : Graph) (q : Query) : LSys.StepFn Atom Nat := fun u =>
  if u < g.1.size then
    let s := g.1.base u
    (row g.1 q s, q.state.at s)
  else (#[], ∅)

/-- `goal` on every path that satisfies all assumptions. -/
def run (g : Graph) (q : Query) (fair : List (Formula Atom)) (goal : Formula Atom) : EmptinessResult (Nat × Nat) :=
  modelCheckFairRoutedOfStep (Formula.assuming fair goal) g.1.roots (system g q) isStep

/-! ## Reading the answer in the exported graph -/

/-- An infinite path as Rust represents one: the state at each position and the slot taken in its row. -/
structure IsPath (g : Raw) (s slot : Nat → Nat) : Prop where
  root : s 0 ∈ g.roots
  inRow : ∀ n, slot n < g.degree (s n)
  next : ∀ n, s (n + 1) = g.target (g.offset (s n) + slot n)

/-- What a path makes true: state columns at the source, step columns at the step taken from it. -/
def truth (g : Raw) (state step : List Column) (s slot : Nat → Nat) : OmegaWord Atom := fun n a =>
  (∃ c, ∃ h : c < state.length, state[c].bit (s n) = true ∧ stateAtom c = a) ∨
  (∃ c, ∃ h : c < step.length, step[c].bit (g.offset (s n) + slot n) = true ∧ stepAtom c = a)

section
variable {g : Graph} {state step : List Column}

theorem slot_lt {s k : Nat} (hs : s < g.1.states) (hk : k < g.1.degree s) :
    g.1.offset s + k < g.1.targets.size := by
  have := g.2.rows s hs
  unfold Raw.degree at hk
  omega

theorem mem_row {g : Raw} {q : Query} {s : Nat} {st : LStep Atom Nat} :
    st ∈ row g q s ↔ ∃ k, k < g.degree s ∧ st = (q.step.at (g.offset s + k), g.lift (g.offset s + k)) := by
  unfold row
  dsimp only
  split
  · obtain ⟨-, hlt, hall⟩ := distinct_spec
      (fun k => (pattern (g.offset s + k) q.step.columns, g.lift (g.offset s + k))) (g.degree s)
    simp only [Array.mem_map]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact ⟨k, hlt k hk, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨j, hj, he⟩ := hall k hk
      simp only [Prod.mk.injEq] at he
      exact ⟨j, hj, by simp only [Labels.at, he.1, he.2]⟩
  · simp only [Array.mem_ofFn]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨k.1, k.2, rfl⟩
    · rintro ⟨k, hk, rfl⟩; exact ⟨⟨k, hk⟩, rfl⟩

theorem mem_system {q : Query} {u : Nat} {st : LStep Atom Nat} (hu : u < g.1.size) :
    st ∈ (system g q u).1 ↔ ∃ k, k < g.1.degree (g.1.base u) ∧
      st = (q.step.at (g.1.offset (g.1.base u) + k), g.1.lift (g.1.offset (g.1.base u) + k)) := by
  simp only [system, hu, ite_true, mem_row]

theorem system_finite (q : Query) :
    FiniteReach g.1.roots (LSys.targets fun s => (system g q s).1) := by
  refine ⟨List.range (g.1.size + g.1.targets.size + 1) ++ (List.range g.1.targets.size).map g.1.lift ++
    (g.1.targets.toList ++ g.1.lifted.toList ++ [0]), fun u hu => ?_⟩
  cases hu with
  | base h =>
    have := g.2.roots _ h
    simp only [List.mem_append, List.mem_range]
    refine .inl (.inl ?_)
    unfold Raw.size
    omega
  | step _ ht =>
    simp only [LSys.targets, Array.mem_map] at ht
    obtain ⟨st, hst, rfl⟩ := ht
    rename_i s _
    by_cases hs : s < g.1.size
    · obtain ⟨k, -, rfl⟩ := (mem_system hs).mp hst
      simp only [Raw.lift, Array.getD_eq_getD_getElem?]
      cases h : g.1.lifted[g.1.offset (g.1.base s) + k]? with
      | none => simp
      | some x =>
        have := Array.mem_of_getElem? h
        simp [this]
    · simp [system, hs] at hst

theorem system_steps (q : List Column × List Column) :
    ∀ s, ∀ st ∈ LSys.totalize (fun s => (system g (.of g.1 q.1 q.2) s).1) s, ∀ a ∈ st.1, isStep a = true := by
  intro s st hst a ha
  have hst := LSys.mem_totalize.mp hst
  split at hst
  · rw [hst] at ha; simp at ha
  · by_cases hs : s < g.1.size
    · obtain ⟨k, -, rfl⟩ := (mem_system hs).mp hst
      obtain ⟨c, -, -, rfl⟩ := Labels.mem_at.mp ha
      simp [Query.of, Labels.of, isStep, stepAtom]
    · simp [system, hs] at hst

/-- Rows are never empty, so Lasso adds no steps of its own. -/
theorem mem_steps {q : Query} {u : Nat} {st : LStep Atom Nat} (hu : u < g.1.size)
    (h : st ∈ LSys.totalize (fun s => (system g q s).1) u) : st ∈ (system g q u).1 := by
  have h := LSys.mem_totalize.mp h
  split at h
  · rename_i he
    have hpos := (g.2.rows _ (g.2.bases _ hu)).1
    have hmem := (mem_system (q := q) hu).mpr ⟨0, by unfold Raw.degree; omega, rfl⟩
    rw [Array.isEmpty_iff.mp he] at hmem
    simp at hmem
  · exact h

/-- The run of the lifted system that follows a path of the exported graph. -/
def liftPath (g : Raw) (s slot : Nat → Nat) : Nat → Nat
  | 0 => s 0
  | n + 1 => g.lift (g.offset (s n) + slot n)

theorem path_lt {s slot : Nat → Nat} (h : IsPath g.1 s slot) : ∀ n, s n < g.1.states := by
  intro n
  induction n with
  | zero => exact g.2.roots _ h.root
  | succ n ih => rw [h.next n]; exact (g.2.steps _ (slot_lt ih (h.inRow n))).1

theorem base_liftPath {s slot : Nat → Nat} (h : IsPath g.1 s slot) (n : Nat) :
    liftPath g.1 s slot n < g.1.size ∧ g.1.base (liftPath g.1 s slot n) = s n := by
  cases n with
  | zero =>
    have := path_lt h 0
    refine ⟨?_, ?_⟩
    · simp only [liftPath, Raw.size]; omega
    · simp [liftPath, Raw.base, this]
  | succ n =>
    have := g.2.steps _ (slot_lt (path_lt h n) (h.inRow n))
    exact ⟨this.2.1, by rw [h.next n]; exact this.2.2⟩

theorem lift_isRun (q : Query) {s slot : Nat → Nat} (h : IsPath g.1 s slot) :
    (LSys.toSpec (fun s => (system g q s).1) g.1.roots (fun s => (system g q s).2)).isRun
      (fun n => (liftPath g.1 s slot n,
        (q.step.at (g.1.offset (s n) + slot n), liftPath g.1 s slot (n + 1)))) := by
  rw [LSys.toSpec_isRun_iff]
  refine ⟨h.root, fun n => ⟨?_, rfl⟩⟩
  obtain ⟨hu, hb⟩ := base_liftPath h n
  refine LSys.mem_totalize_of_mem ((mem_system hu).mpr ⟨slot n, ?_, ?_⟩)
  · rw [hb]; exact h.inRow n
  · rw [hb]; rfl

theorem valuation_eq {ρ : Nat → LSys.Edge Atom Nat} {s slot : Nat → Nat}
    (hs : ∀ n, (ρ n).1 < g.1.size ∧ g.1.base (ρ n).1 = s n)
    (hl : ∀ n, (ρ n).2.1 = (Query.of g.1 state step).step.at (g.1.offset (s n) + slot n)) :
    LSys.valuation (fun s => (system g (.of g.1 state step) s).2) ρ = truth g.1 state step s slot := by
  funext n a
  apply propext
  simp only [LSys.valuation, LSys.mem_letter, hl n, truth]
  refine or_congr ?_ ?_
  · simp only [system, (hs n).1, ite_true, (hs n).2, Labels.mem_at]
    rfl
  · rw [Labels.mem_at]
    rfl

/-- An `.empty` answer covers every path of the exported graph. -/
theorem empty_sound {fair : List (Formula Atom)} {goal : Formula Atom} {k : Nat}
    (h : run g (.of g.1 state step) fair goal = .empty k) {s slot : Nat → Nat} (hp : IsPath g.1 s slot) :
    (Formula.assuming fair goal).directSatisfies (truth g.1 state step s slot) := by
  have := modelCheckFairRoutedOfStep_empty_unsat _ _ _ _ (system_finite _) h _ (lift_isRun _ hp)
  rwa [valuation_eq (s := s) (slot := slot) (base_liftPath hp) (fun _ => rfl)] at this

/-- A `.nonEmpty` answer is about some path of the exported graph. -/
theorem nonEmpty_sound {fair : List (Formula Atom)} {goal : Formula Atom} {stem loop : List (Nat × Nat)}
    (h : run g (.of g.1 state step) fair goal = .nonEmpty stem loop) :
    ∃ s slot, IsPath g.1 s slot ∧ (∀ n, (lassoAt stem loop.tail n).map (g.1.base ·.1) = some (s n)) ∧
      ¬ (Formula.assuming fair goal).directSatisfies (truth g.1 state step s slot) := by
  obtain ⟨ρ, hrun, hviol, hstates⟩ := modelCheckFairRoutedOfStep_nonEmpty_sat _ _ _ _
    (system_steps (state, step)) (fun _ => system_finite _) h
  rw [LSys.toSpec_isRun_iff] at hrun
  obtain ⟨hroot, hstep⟩ := hrun
  have hsize : ∀ n, (ρ n).1 < g.1.size := by
    intro n
    induction n with
    | zero => have := g.2.roots _ hroot; unfold Raw.size; omega
    | succ n ih =>
      rw [← (hstep n).2]
      obtain ⟨k, hk, he⟩ := (mem_system ih).mp (mem_steps ih (hstep n).1)
      rw [he]
      exact (g.2.steps _ (slot_lt (g.2.bases _ ih) hk)).2.1
  have hsteps := fun n => (mem_system (hsize n)).mp (mem_steps (hsize n) (hstep n).1)
  let s := fun n => g.1.base (ρ n).1
  let slot := fun n => (hsteps n).choose
  have hk : ∀ n, slot n < g.1.degree (s n) := fun n => (hsteps n).choose_spec.1
  have he : ∀ n, (ρ n).2 = _ := fun n => (hsteps n).choose_spec.2
  refine ⟨s, slot, ⟨?_, hk, fun n => ?_⟩, fun n => ?_, ?_⟩
  · have hr := g.2.roots _ hroot
    show g.1.base (ρ 0).1 ∈ _
    simp only [Raw.base, hr, ite_true]
    exact hroot
  · show g.1.base (ρ (n + 1)).1 = _
    rw [← (hstep n).2, he n]
    exact (g.2.steps _ (slot_lt (g.2.bases _ (hsize n)) (hk n))).2.2
  · have := congrArg (Option.map g.1.base) (hstates n)
    simpa [Option.map_map] using this
  · rwa [valuation_eq (s := s) (slot := slot) (fun n => ⟨hsize n, rfl⟩) (fun n => by rw [he n])] at hviol
end

/-! ## Fairness in plain terms -/

/-- A fairness class: a state column for where it is enabled, a step column for when it is taken. -/
structure Fair where
  strong : Bool
  enabled : Nat
  taken : Nat

/-- `F G enabled → G F taken`, or `G F enabled → G F taken` if strong. -/
def Fair.formula (f : Fair) : Formula Atom :=
  let enabled := .atom (stateAtom f.enabled)
  .implies (if f.strong then .always (.eventually enabled) else .eventually (.always enabled))
    (.always (.eventually (.atom (stepAtom f.taken))))

def Fair.holds (f : Fair) (w : OmegaWord Atom) : Prop :=
  (if f.strong then ∀ n, ∃ m, n ≤ m ∧ w m (stateAtom f.enabled)
    else ∃ n, ∀ m, n ≤ m → w m (stateAtom f.enabled)) →
  ∀ n, ∃ m, n ≤ m ∧ w m (stepAtom f.taken)

theorem recurs {w : OmegaWord Atom} {a : Atom} :
    (Formula.always (.eventually (.atom a))).directSatisfies w ↔ ∀ n, ∃ m, n ≤ m ∧ w m a := by
  simp only [Formula.directSatisfies, Lentil.exec.drop]
  constructor
  · intro h n
    obtain ⟨j, hj⟩ := h n
    exact ⟨_, by omega, hj⟩
  · intro h n
    obtain ⟨m, hm, ha⟩ := h n
    refine ⟨m - n, ?_⟩
    have : 0 + (m - n) + n = m := by omega
    rwa [this]

theorem persists {w : OmegaWord Atom} {a : Atom} :
    (Formula.eventually (.always (.atom a))).directSatisfies w ↔ ∃ n, ∀ m, n ≤ m → w m a := by
  simp only [Formula.directSatisfies, Lentil.exec.drop]
  constructor
  · rintro ⟨n, h⟩
    refine ⟨n, fun m hm => ?_⟩
    have := h (m - n)
    have e : 0 + (m - n) + n = m := by omega
    rwa [e] at this
  · rintro ⟨n, h⟩
    exact ⟨n, fun j => h _ (by omega)⟩

theorem Fair.formula_iff (f : Fair) (w : OmegaWord Atom) : f.formula.directSatisfies w ↔ f.holds w := by
  unfold Fair.formula Fair.holds
  dsimp only
  rw [Formula.directSatisfies, recurs]
  split
  · rw [recurs]
  · rw [persists]

theorem assuming_iff (fs : List Fair) (goal : Formula Atom) (w : OmegaWord Atom) :
    (Formula.assuming (fs.map Fair.formula) goal).directSatisfies w ↔
      ((∀ f ∈ fs, f.holds w) → goal.directSatisfies w) := by
  cases fs with
  | nil => simp [Formula.assuming]
  | cons f fs =>
    show (Formula.implies (Formula.conj ((f :: fs).map Fair.formula)) goal).directSatisfies w ↔ _
    rw [Formula.directSatisfies, Formula.directSatisfies_conj]
    simp only [List.forall_mem_map, Fair.formula_iff]

/-! ## What the worker's answers mean -/

/-- Does every fair path satisfy the property? -/
def checkProperty (g : Graph) (state step : List Column) (fs : List Fair) (goal : Formula Atom) :=
  run g (.of g.1 state step) (fs.map Fair.formula) goal

/-- Is there a fair path? `.nonEmpty` is a yes. -/
def checkFeasible (g : Graph) (state step : List Column) (fs : List Fair) :=
  run g (.of g.1 state step) (fs.map Fair.formula) .ff

variable {g : Graph} {state step : List Column} {fs : List Fair} {goal : Formula Atom}

theorem verified_sound {k : Nat} (h : checkProperty g state step fs goal = .empty k) :
    ∀ s slot, IsPath g.1 s slot → (∀ f ∈ fs, f.holds (truth g.1 state step s slot)) →
      goal.directSatisfies (truth g.1 state step s slot) :=
  fun _ _ hp => (assuming_iff _ _ _).mp (empty_sound h hp)

theorem infeasible_sound {k : Nat} (h : checkFeasible g state step fs = .empty k) :
    ∀ s slot, IsPath g.1 s slot → ¬ ∀ f ∈ fs, f.holds (truth g.1 state step s slot) :=
  fun _ _ hp hf => (assuming_iff _ _ _).mp (empty_sound h hp) hf

theorem violated_sound {stem loop : List (Nat × Nat)}
    (h : checkProperty g state step fs goal = .nonEmpty stem loop) :
    ∃ s slot, IsPath g.1 s slot ∧ (∀ n, (lassoAt stem loop.tail n).map (g.1.base ·.1) = some (s n)) ∧
      (∀ f ∈ fs, f.holds (truth g.1 state step s slot)) ∧ ¬ goal.directSatisfies (truth g.1 state step s slot) := by
  obtain ⟨s, slot, hp, hs, hv⟩ := nonEmpty_sound h
  exact ⟨s, slot, hp, hs, by simpa [assuming_iff] using hv⟩

theorem feasible_sound {stem loop : List (Nat × Nat)}
    (h : checkFeasible g state step fs = .nonEmpty stem loop) :
    ∃ s slot, IsPath g.1 s slot ∧ (∀ n, (lassoAt stem loop.tail n).map (g.1.base ·.1) = some (s n)) ∧
      ∀ f ∈ fs, f.holds (truth g.1 state step s slot) := by
  obtain ⟨s, slot, hp, hs, hv⟩ := nonEmpty_sound h
  exact ⟨s, slot, hp, hs, by simpa [assuming_iff, Formula.directSatisfies] using hv⟩

/-! The build fails if a proof above is missing or rests on anything beyond Lean's three standard axioms. -/

/-- info: 'StaterightLasso.verified_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms verified_sound

/-- info: 'StaterightLasso.infeasible_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms infeasible_sound

/-- info: 'StaterightLasso.violated_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms violated_sound

/-- info: 'StaterightLasso.feasible_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms feasible_sound

end StaterightLasso
