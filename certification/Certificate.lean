import Std

/- All claims are relative to the finite table interpreted as M.
   Explicit transitions count as service, including real self-loops.
   A run may also stutter at any point. -/
namespace Certificate

structure M where
  roots : List Nat
  succ : Nat → List Nat
  safe : Nat → Bool
  goal : Nat → Bool

def Run (m : M) (x : Nat → Nat) : Prop :=
  x 0 ∈ m.roots ∧ ∀ i, x (i+1) = x i ∨ x (i+1) ∈ m.succ (x i)

-- WF of the union of real moves. The intended positive application has
-- no real self-loops outside the goal (enforced by the ranking check).
def Service (m : M) (x : Nat → Nat) : Prop :=
  ∀ i, (∀ j, i ≤ j → m.succ (x j) ≠ []) →
    ∃ j, i ≤ j ∧ x (j+1) ∈ m.succ (x j)

def invariant (m : M) (d : List Nat) : Bool :=
  m.roots.all (fun i => d.contains i) &&
    d.all (fun s => m.safe s && (m.succ s).all (fun t => d.contains t))

theorem safety {m : M} {d : List Nat} (ok : invariant m d)
    {x : Nat → Nat} (run : Run m x) : ∀ i, m.safe (x i) = true := by
  simp [invariant, List.all_eq_true] at ok
  have inv : ∀ i, x i ∈ d := by
    intro i
    induction i with
    | zero => exact ok.1 _ run.1
    | succ i ih =>
      rcases run.2 i with h|h
      · exact h.symm ▸ ih
      · exact (ok.2 _ ih).2 _ h
  exact fun i => (ok.2 _ (inv i)).1

def ranked (m : M) (d : List Nat) (r : Nat → Nat) : Bool :=
  m.roots.all (fun s => m.goal s || d.contains s) &&
  d.all (fun s => !(m.succ s).isEmpty &&
    (m.succ s).all (fun t => m.goal t || (d.contains t && decide (r t < r s))))

-- No nonincreasing natural-valued sequence descends infinitely often.
theorem stabilizes (a : Nat → Nat) (mono : ∀ i, a (i+1) ≤ a i) :
    ∃ k, ∀ j, k ≤ j → a j = a k := by
  have least : ∀ n i, a i ≤ n → ∃ k, ∀ j, a k ≤ a j := by
    intro n
    induction n with
    | zero =>
      intro i hi
      exact ⟨i, fun j => Nat.le_trans hi (Nat.zero_le _)⟩
    | succ n ih =>
      intro i hi
      by_cases h : ∃ j, a j ≤ n
      · obtain ⟨j,hj⟩ := h
        exact ih j hj
      · exact ⟨i, fun j => Nat.le_trans hi (Nat.lt_of_not_ge (fun hj => h ⟨j,hj⟩))⟩
  obtain ⟨k,h⟩ := least (a 0) 0 (Nat.le_refl _)
  refine ⟨k, fun j hj => Nat.le_antisymm ?_ (h j)⟩
  induction hj with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans (mono _) ih

theorem progress {m : M} {d : List Nat} {r : Nat → Nat}
    (ok : ranked m d r) {x : Nat → Nat} (run : Run m x) (fair : Service m x) :
    ∃ i, m.goal (x i) = true := by
  simp [ranked, List.all_eq_true] at ok
  apply Classical.byContradiction
  intro absent
  have bad : ∀ i, m.goal (x i) ≠ true := fun i h => absent ⟨i,h⟩
  have inv : ∀ i, x i ∈ d := by
    intro i
    induction i with
    | zero => exact (ok.1 _ run.1).resolve_left (bad 0)
    | succ i ih =>
      rcases run.2 i with h|h
      · exact h.symm ▸ ih
      · exact (((ok.2 _ ih).2 _ h).resolve_left (bad (i+1))).1
  have strict : ∀ i, x (i+1) ∈ m.succ (x i) → r (x (i+1)) < r (x i) :=
    fun i h => (((ok.2 _ (inv i)).2 _ h).resolve_left (bad (i+1))).2
  have mono : ∀ i, r (x (i+1)) ≤ r (x i) := by
    intro i
    rcases run.2 i with h|h
    · rw [h]
      exact Nat.le_refl _
    · exact Nat.le_of_lt (strict i h)
  obtain ⟨k,h⟩ := stabilizes (fun i => r (x i)) mono
  obtain ⟨j,hj,step⟩ := fair k (fun i _ => (ok.2 _ (inv i)).1)
  have lt := strict j step
  have h₁ := h j hj
  have h₂ := h (j+1) (Nat.le_succ_of_le hj)
  omega


-- A lasso lists source states. Its last transition returns to entry.
-- This fragment accepts only real transitions or terminal stutters.
structure Lasso where
  path : List Nat
  entry : Nat

def Lasso.advance (t : Lasso) (i : Nat) : Nat :=
  if i+1 < t.path.length then i+1 else t.entry

def Lasso.state (t : Lasso) (i : Nat) : Nat := t.path[i]?.getD 0

def Lasso.pos (t : Lasso) : Nat → Nat
  | 0 => 0
  | n+1 => t.advance (t.pos n)

def refutes (m : M) (t : Lasso) : Bool :=
  decide (t.entry < t.path.length) && m.roots.contains (t.state 0) &&
  (List.range t.path.length).all (fun i =>
    let s := t.state i
    let u := t.state (t.advance i)
    !m.goal s && ((m.succ s).contains u || ((m.succ s).isEmpty && u == s)))

theorem counterexample {m : M} {t : Lasso} (ok : refutes m t) :
    ∃ x, Run m x ∧ Service m x ∧ ∀ i, m.goal (x i) = false := by
  simp [refutes, List.all_eq_true] at ok
  have bound : ∀ n, t.pos n < t.path.length := by
    intro n
    cases n with
    | zero => exact Nat.lt_of_le_of_lt (Nat.zero_le t.entry) ok.1.1
    | succ n => simp only [Lasso.pos, Lasso.advance]
                split
                · assumption
                · exact ok.1.1
  let x := fun i => t.state (t.pos i)
  have step : ∀ i, x (i+1) ∈ m.succ (x i) ∨
      (m.succ (x i) = [] ∧ x (i+1) = x i) :=
    fun i => (ok.2 _ (bound i)).2
  refine ⟨x,⟨ok.1.2,?_⟩,?_,fun i => (ok.2 _ (bound i)).1⟩
  · intro i
    exact (step i).elim Or.inr (fun h => Or.inl h.2)
  · intro i enabled
    exact ⟨i,Nat.le_refl _,(step i).resolve_right (fun h => enabled i (Nat.le_refl _) h.1)⟩

end Certificate
