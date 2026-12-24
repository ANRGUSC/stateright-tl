import Std

/-!
An independent CTL evaluator and checker for rank certificates.

The semantics is the modal fixed-point semantics of CTL on a supplied, completed
finite graph. All predecessors include every edge, even silent self-loops.
No fairness is imposed. Graph construction, atom evaluation and correspondence
between a Rust request and its exported formula are outside these theorems.
We do not model the order of the Rust worklist. Instead a local certificate
checks its final result, regardless of the order used to discover states.
-/
namespace BranchCTL

abbrev Graph (n : Nat) := Fin n → List (Fin n)
abbrev Label (n : Nat) := Fin n → Bool
abbrev Pred (n : Nat) := Fin n → Prop

inductive Formula (n : Nat) where
  | atom (values : Label n)
  | neg (a : Formula n)
  | conj (a b : Formula n)
  | disj (a b : Formula n)
  | next (all : Bool) (a : Formula n)
  | until (all : Bool) (guard goal : Formula n)
  | globally (all : Bool) (a : Formula n)

variable {n : Nat}

/-- True selects universal branching, false selects existential branching. -/
def Pre (g : Graph n) (all : Bool) (p : Pred n) (s : Fin n) : Prop :=
  if all then ∀ t ∈ g s, p t else ∃ t ∈ g s, p t

/-- The intersection of *all* pre-fixed points of goal ∨ (guard ∧ Pre X).
This excludes self-supporting cycles that never reach the goal. -/
def Until (g : Graph n) (all : Bool) (guard goal : Pred n) (s : Fin n) : Prop :=
  ∀ X : Pred n, (∀ i, goal i ∨ (guard i ∧ Pre g all X i) → X i) → X s

def Holds (g : Graph n) : Formula n → Pred n
  | .atom v => fun s => v s = true
  | .neg a => fun s => ¬ Holds g a s
  | .conj a b => fun s => Holds g a s ∧ Holds g b s
  | .disj a b => fun s => Holds g a s ∨ Holds g b s
  | .next all a => Pre g all (Holds g a)
  | .until all a b => Until g all (Holds g a) (Holds g b)
  | .globally all a =>
      fun s => ¬ Until g (!all) (fun _ => True) (fun t => ¬ Holds g a t) s

private theorem pre_mono {p q : Pred n} (g : Graph n) (all : Bool) (s : Fin n)
    (h : ∀ t, p t → q t) : Pre g all p s → Pre g all q s := by
  cases all <;> simp only [Pre, Bool.false_eq_true, ite_false, ite_true]
  · rintro ⟨t, ht, hp⟩
    exact ⟨t, ht, h t hp⟩
  · exact fun hp t ht => h t (hp t ht)

def preB (g : Graph n) (all : Bool) (p : Label n) (s : Fin n) : Bool :=
  if all then (g s).all p else (g s).any p

theorem preB_spec (g : Graph n) (all : Bool) (p : Label n) (s : Fin n) :
    preB g all p s = true ↔ Pre g all (fun t => p t = true) s := by
  cases all <;> simp [preB, Pre, List.all_eq_true, List.any_eq_true]

/-- Materialize each row once. Without this, evaluating the next iteration
would recursively recompute a predecessor tree for each lookup. -/
private def tab (p : Label n) : Label n :=
  let a := Array.ofFn p
  fun s => a[s.val]'(by simp [a])

@[simp] private theorem tab_eq (p : Label n) (s : Fin n) : tab p s = p s := by
  simp [tab]

def approx (g : Graph n) (all : Bool) (guard goal : Label n) : Nat → Label n
  | 0 => fun _ => false
  | k+1 =>
    let prev := approx g all guard goal k
    tab (fun i => goal i || (guard i && preB g all prev i))

private theorem step (g : Graph n) (all : Bool) (a b : Label n) (k : Nat) (i : Fin n) :
    approx g all a b (k+1) i = true ↔
      b i = true ∨ (a i = true ∧ Pre g all (fun t => approx g all a b k t = true) i) := by
  simp only [approx, tab_eq, Bool.or_eq_true, Bool.and_eq_true, preB_spec]

private theorem grows (g : Graph n) (all : Bool) (a b : Label n) (k : Nat) :
    ∀ i, approx g all a b k i = true → approx g all a b (k+1) i = true := by
  induction k with
  | zero => simp [approx]
  | succ k ih =>
    intro i h
    rw [step] at h ⊢
    exact h.imp_right (fun hp => ⟨hp.1, pre_mono g all i ih hp.2⟩)

private theorem filtered_sub {α : Type} (p q : α → Bool) (h : ∀ i, p i = true → q i = true)
    (xs : List α) : (xs.filter p).Sublist (xs.filter q) := by
  induction xs with
  | nil => exact .slnil
  | cons i xs ih =>
    cases hp : p i with
    | true => simpa [List.filter, hp, h i hp] using ih.cons_cons i
    | false =>
      cases hq : q i with
      | false => simpa [List.filter, hp, hq] using ih
      | true => simpa [List.filter, hp, hq] using ih.cons i

/-- Unless iteration has stabilized, each successive truth set is strictly
larger. This also handles the zero-state case. -/
private theorem stable (g : Graph n) (all : Bool) (a b : Label n) :
    approx g all a b n = approx g all a b (n+1) := by
  let v := approx g all a b
  let row := fun k => (List.finRange n).filter (v k)
  have lt (k : Nat) (hne : v k ≠ v (k+1)) :
      (row k).length < (row (k+1)).length := by
    have sub : (row k).Sublist (row (k+1)) :=
      filtered_sub _ _ (grows g all a b k) _
    exact Nat.lt_of_le_of_ne sub.length_le (by
      intro eq
      have same := sub.eq_of_length eq
      apply hne
      funext i
      have hi : i ∈ row k ↔ i ∈ row (k+1) := by rw [same]
      simp [row] at hi
      exact hi)
  have bound : ∀ k, v k ≠ v (k+1) → k+1 ≤ (row (k+1)).length := by
    intro k
    induction k with
    | zero => exact fun ne => Nat.lt_of_le_of_lt (Nat.zero_le _) (lt 0 ne)
    | succ k ih =>
      intro ne
      have prev : v k ≠ v (k+1) := by
        intro e
        apply ne
        exact congrArg (fun q => tab (fun i => b i || (a i && preB g all q i))) e
      exact Nat.lt_of_le_of_lt (ih prev) (lt (k+1) ne)
  apply Classical.byContradiction
  intro ne
  have h := bound n ne
  have ub := List.length_filter_le (v (n+1)) (List.finRange n)
  rw [List.length_finRange] at ub
  exact Nat.not_succ_le_self n (Nat.le_trans h ub)

theorem approx_spec (g : Graph n) (all : Bool) (a b : Label n) (s : Fin n) :
    approx g all a b n s = true ↔
      Until g all (fun t => a t = true) (fun t => b t = true) s := by
  constructor
  · intro h X closed
    have incl (k : Nat) : ∀ i, approx g all a b k i = true → X i := by
      induction k with
      | zero => simp [approx]
      | succ k ih =>
        intro i hi
        rw [step] at hi
        exact closed i (hi.imp_right (fun hp => ⟨hp.1, pre_mono g all i ih hp.2⟩))
    exact incl n s h
  · intro h
    apply h (fun i => approx g all a b n i = true)
    intro i hi
    exact (congrFun (stable g all a b) i).trans ((step g all a b n i).mpr hi)

/-- Independent reference evaluation. A constant is an atom with a constant row. -/
def eval (g : Graph n) : Formula n → Label n
  | .atom v => v
  | .neg a => tab (fun s => !(eval g a s))
  | .conj a b => tab (fun s => eval g a s && eval g b s)
  | .disj a b => tab (fun s => eval g a s || eval g b s)
  | .next all a => tab (preB g all (eval g a))
  | .until all a b => approx g all (eval g a) (eval g b) n
  | .globally all a =>
    let bad := approx g (!all) (fun _ => true) (fun t => !(eval g a t)) n
    tab (fun s => !(bad s))

theorem eval_spec (g : Graph n) (f : Formula n) (s : Fin n) :
    eval g f s = true ↔ Holds g f s := by
  induction f generalizing s with
  | atom v => rfl
  | neg a ih => simp [eval, Holds, ← ih]
  | conj a b ha hb => simp [eval, Holds, ha, hb]
  | disj a b ha hb => simp [eval, Holds, ha, hb]
  | next all a ih =>
    simp only [eval, Holds, tab_eq, preB_spec]
    rw [show (fun t => eval g a t = true) = Holds g a from funext fun t => propext (ih t)]
  | «until» all a b ha hb =>
    simp only [eval, Holds, approx_spec]
    rw [show (fun t => eval g a t = true) = Holds g a from funext fun t => propext (ha t),
        show (fun t => eval g b t = true) = Holds g b from funext fun t => propext (hb t)]
  | globally all a ih =>
    simp only [eval, Holds, tab_eq, Bool.not_eq_true', ← Bool.not_eq_true,
      approx_spec, ih, eq_self]

def checkLabels (g : Graph n) (f : Formula n) (labels : Label n) : Bool :=
  let actual := eval g f
  (List.finRange n).all fun s => labels s == actual s

theorem checkLabels_sound (g : Graph n) (f : Formula n) (labels : Label n)
    (h : checkLabels g f labels = true) (s : Fin n) :
    labels s = true ↔ Holds g f s := by
  have eq := List.all_eq_true.mp h s (List.mem_finRange s)
  rw [eq_of_beq eq]
  exact eval_spec g f s

theorem checkLabels_complete (g : Graph n) (f : Formula n) (labels : Label n)
    (h : ∀ s, labels s = true ↔ Holds g f s) :
    checkLabels g f labels = true := by
  apply List.all_eq_true.mpr
  intro s _
  exact beq_iff_eq.mpr (Bool.eq_iff_iff.mpr ((h s).trans (eval_spec g f s).symm))

/-- Check both inclusions for a proposed EU/AU row. The first test enforces
closure, including at every *false* state. The second requires all positive
non-goal claims to be justified by smaller ranks. Ranks of other states need
not be constrained for soundness. -/
def checkUntil (g : Graph n) (all : Bool) (guard goal labels : Label n)
    (rank : Fin n → Nat) : Bool :=
  (List.finRange n).all fun s =>
    (!(goal s || (guard s && preB g all labels s)) || labels s) &&
    (!labels s || goal s || (guard s &&
      preB g all (fun t => labels t && decide (rank t < rank s)) s))

theorem checkUntil_sound (g : Graph n) (all : Bool) (guard goal labels : Label n)
    (rank : Fin n → Nat) (h : checkUntil g all guard goal labels rank = true) (s : Fin n) :
    labels s = true ↔ Until g all (fun i => guard i = true) (fun i => goal i = true) s := by
  have atState := fun i => List.all_eq_true.mp h i (List.mem_finRange i)
  constructor
  · intro hs X closed
    have incl (k : Nat) : ∀ i, rank i = k → labels i = true → X i := by
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro i hk hi
        have pos := (Bool.and_eq_true _ _ |>.mp (atState i)).2
        simp only [hi, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
          preB_spec, decide_eq_true_eq] at pos
        apply closed
        rcases pos with done | ⟨hg, hp⟩
        · exact .inl done
        · exact .inr ⟨hg, pre_mono g all i (fun t ht =>
            ih (rank t) (hk ▸ ht.2) t rfl ht.1) hp⟩
    exact incl (rank s) s rfl hs
  · intro hs
    apply hs (fun t => labels t = true)
    intro i hi
    have neg := (Bool.and_eq_true _ _ |>.mp (atState i)).1
    have req : (goal i || (guard i && preB g all labels i)) = true := by
      simpa only [Bool.or_eq_true, Bool.and_eq_true, preB_spec] using hi
    simpa [req] using neg

/-- A slow reference rank generator for completeness. An actual exporter can
use the more efficient discovery order of its reverse-edge worklist. -/
def firstRound (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k+1 => if p k then firstRound p k else k+1

private theorem firstRound_spec (p : Nat → Bool)
    (mono : ∀ k, p k = true → p (k+1) = true) (k : Nat) :
    (p k = true → p (firstRound p k) = true) ∧
    (∀ j, j ≤ k → p j = true → firstRound p k ≤ j) := by
  induction k with
  | zero => simp [firstRound]
  | succ k ih =>
    cases h : p k with
    | false =>
      simp only [firstRound, h, Bool.false_eq_true, ite_false]
      refine ⟨id, ?_⟩
      intro j hj hp
      by_cases je : j = k+1
      · omega
      have up : ∀ l, j ≤ l → p l = true := by
        intro l hle
        induction hle with
        | refl => exact hp
        | step _ ih' => exact mono _ ih'
      have := up k (by omega)
      simp [h] at this
    | true =>
      simp only [firstRound, h, ite_true]
      refine ⟨fun _ => ih.1 h, ?_⟩
      intro j hj hp
      by_cases je : j = k+1
      · exact Nat.le_trans (ih.2 k (Nat.le_refl _) h) (by omega)
      · exact ih.2 j (by omega) hp

def ranks (g : Graph n) (all : Bool) (a b : Label n) (s : Fin n) : Nat :=
  firstRound (fun k => approx g all a b k s) n

/-- Every exact row has a locally checkable certificate. -/
theorem checkUntil_complete (g : Graph n) (all : Bool) (a b labels : Label n)
    (h : ∀ i, labels i = true ↔ Until g all (fun t => a t = true) (fun t => b t = true) i) :
    checkUntil g all a b labels (ranks g all a b) = true := by
  let v := approx g all a b
  let r := ranks g all a b
  have eq : labels = v n := by
    funext i
    exact Bool.eq_iff_iff.mpr ((h i).trans (approx_spec g all a b i).symm)
  have rankSpec (s : Fin n) :
      (v n s = true → v (r s) s = true) ∧
      (∀ j, j ≤ n → v j s = true → r s ≤ j) :=
    firstRound_spec (fun k => v k s) (fun k => grows g all a b k s) n
  rw [eq]
  apply List.all_eq_true.mpr
  intro s _
  apply (Bool.and_eq_true _ _).mpr
  constructor
  · have fix : (b s || (a s && preB g all (v n) s)) = v n s := by
      exact Bool.eq_iff_iff.mpr (by
        unfold v
        rw [congrFun (stable g all a b) s] -- unfold only the right-hand side
        simp only [step, Bool.or_eq_true, Bool.and_eq_true, preB_spec])
    rw [fix]
    simp
  · cases hs : v n s with
    | false => simp
    | true =>
      have pos := (rankSpec s).1 hs
      have le := (rankSpec s).2 n (Nat.le_refl _) hs
      cases hr : r s with
      | zero =>
        rw [hr] at pos
        simp [v, approx] at pos
      | succ k =>
        rw [hr] at pos le
        rw [step] at pos
        simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
          preB_spec, decide_eq_true_eq]
        apply pos.imp_right
        intro hp
        refine ⟨hp.1, pre_mono g all s ?_ hp.2⟩
        intro t ht
        have hlt : r t ≤ k := (rankSpec t).2 k (by omega) ht
        have mem : v n t = true := by
          have up : ∀ l, k ≤ l → v l t = true := by
            intro l hle
            induction hle with
            | refl => exact ht
            | step m ih => exact grows g all a b _ t ih
          exact up n (by omega)
        exact ⟨mem, show r t < r s by omega⟩

/-! ## Connection with infinite-path semantics -/

def Total (g : Graph n) : Prop := ∀ i, ∃ j, j ∈ g i

def Path (g : Graph n) (s : Fin n) (ρ : Nat → Fin n) : Prop :=
  ρ 0 = s ∧ ∀ k, ρ (k+1) ∈ g (ρ k)

def Hit (a b : Pred n) (ρ : Nat → Fin n) : Prop :=
  ∃ j, b (ρ j) ∧ ∀ k, k < j → a (ρ k)

private def follow (f : Fin n → Fin n) (s : Fin n) : Nat → Fin n
  | 0 => s
  | k+1 => f (follow f s k)

private theorem until_intro (g : Graph n) (all : Bool) (a b : Pred n) (s : Fin n)
    (h : b s ∨ (a s ∧ Pre g all (Until g all a b) s)) : Until g all a b s := by
  intro X closed
  exact closed s (h.imp_right (fun hp =>
    ⟨hp.1, pre_mono g all s (fun _ ht => ht X closed) hp.2⟩))

/-- EU is exactly the existence of an infinite run with a finite until witness.
Seriality is used to extend a witness that ends immediately at its goal. -/
theorem eu_path (g : Graph n) (total : Total g) (a b : Pred n) (s : Fin n) :
    Until g false a b s ↔ ∃ ρ, Path g s ρ ∧ Hit a b ρ := by
  constructor
  · intro h
    apply h (fun i => ∃ ρ, Path g i ρ ∧ Hit a b ρ)
    intro i hi
    rcases hi with goal | ⟨guard, pred⟩
    · let f := fun t => Classical.choose (total t)
      exact ⟨follow f i, ⟨rfl, fun k => Classical.choose_spec (total (follow f i k))⟩,
        ⟨0, goal, fun k lt => False.elim (Nat.not_lt_zero k lt)⟩⟩
    · change ∃ t ∈ g i, ∃ ρ, Path g t ρ ∧ Hit a b ρ at pred
      obtain ⟨t, ht, ρ, ⟨hr, he⟩, j, hj, ha⟩ := pred
      let σ : Nat → Fin n := fun k => match k with
        | 0 => i
        | k+1 => ρ k
      refine ⟨σ, ⟨rfl, ?_⟩, j+1, hj, ?_⟩
      · intro k
        cases k with
        | zero => exact show ρ 0 ∈ g i from hr.symm ▸ ht
        | succ k => exact he k
      · intro k hk
        cases k with
        | zero => exact guard
        | succ k => exact ha k (Nat.lt_of_succ_lt_succ hk)
  · rintro ⟨ρ, ⟨hr, he⟩, j, hj, ha⟩
    intro X closed
    have back (k : Nat) : ∀ i, i + k = j → X (ρ i) := by
      induction k with
      | zero =>
        intro i hi
        rw [show i = j by omega]
        exact closed _ (.inl hj)
      | succ k ih =>
        intro i hi
        apply closed
        exact .inr ⟨ha i (by omega), show ∃ t ∈ g (ρ i), X t from
          ⟨ρ (i+1), he i, ih (i+1) (by omega)⟩⟩
    rw [← hr]
    exact back j 0 (by omega)

/-- AU is exactly the requirement that every run eventually hits the goal
after a guard prefix. If a state is outside the fixed point we can keep
choosing a successor outside it until the guard fails, or forever. -/
theorem au_path (g : Graph n) (total : Total g) (a b : Pred n) (s : Fin n) :
    Until g true a b s ↔ ∀ ρ, Path g s ρ → Hit a b ρ := by
  constructor
  · intro h
    apply h (fun i => ∀ ρ, Path g i ρ → Hit a b ρ)
    intro i hi ρ hp
    rcases hi with goal | ⟨guard, pred⟩
    · exact ⟨0, hp.1.symm ▸ goal, fun k lt => False.elim (Nat.not_lt_zero k lt)⟩
    · change ∀ t ∈ g i, ∀ σ, Path g t σ → Hit a b σ at pred
      have he : ρ 1 ∈ g i := by simpa [hp.1] using hp.2 0
      obtain ⟨j, hj, ha⟩ := pred (ρ 1) he (fun k => ρ (k+1)) ⟨rfl, fun k => hp.2 (k+1)⟩
      refine ⟨j+1, hj, ?_⟩
      intro k hk
      cases k with
      | zero => exact hp.1.symm ▸ guard
      | succ k => exact ha k (Nat.lt_of_succ_lt_succ hk)
  · intro h
    let U := Until g true a b
    have choice (i : Fin n) : ∃ t ∈ g i, (¬ U i → a i → ¬ U t) := by
      by_cases bad : ¬ U i ∧ a i
      · apply Classical.byContradiction
        intro fail
        apply bad.1
        apply until_intro
        refine .inr ⟨bad.2, ?_⟩
        change ∀ t ∈ g i, U t
        intro t ht
        exact Classical.byContradiction fun hnt => fail ⟨t, ht, fun _ _ => hnt⟩
      · obtain ⟨t, ht⟩ := total i
        exact ⟨t, ht, fun hn ha => False.elim (bad ⟨hn, ha⟩)⟩
    let f := fun i => Classical.choose (choice i)
    let ρ := follow f s
    have prop (k : Nat) : ρ (k+1) ∈ g (ρ k) ∧ (¬ U (ρ k) → a (ρ k) → ¬ U (ρ (k+1))) :=
      Classical.choose_spec (choice (ρ k))
    obtain ⟨j, hj, ha⟩ := h ρ ⟨rfl, fun k => (prop k).1⟩
    apply Classical.byContradiction
    intro bad
    have out : ∀ k, k ≤ j → ¬ U (ρ k) := by
      intro k
      induction k with
      | zero => exact fun _ => bad
      | succ k ih =>
        intro hk
        exact (prop k).2 (ih (by omega)) (ha k hk)
    exact out j (Nat.le_refl _) (until_intro g true a b (ρ j) (.inl hj))

theorem eg_path (g : Graph n) (total : Total g) (a : Formula n) (s : Fin n) :
    Holds g (.globally false a) s ↔
      ∃ ρ, Path g s ρ ∧ ∀ k, Holds g a (ρ k) := by
  simp [Holds, au_path g total, Hit, Classical.not_forall]

theorem ag_path (g : Graph n) (total : Total g) (a : Formula n) (s : Fin n) :
    Holds g (.globally true a) s ↔
      ∀ ρ, Path g s ρ → ∀ k, Holds g a (ρ k) := by
  simp [Holds, eu_path g total, Hit]

/-! ## Worklist discovery order

A push is justified by the goal or by the guard and a predecessor test over
already discovered states. Stack, queue and parallel-edge counters are abstracted
away. The final row must still be closed. Verifying these two hypotheses for
the Rust loops themselves would be an additional refinement theorem.
-/
def put {α : Type} (row : Fin n → α) (i : Fin n) (v : α) : Fin n → α :=
  fun j => if j = i then v else row j

inductive Discovery (g : Graph n) (all : Bool) (a b : Label n) :
    Nat → Label n → (Fin n → Nat) → Prop where
  | empty : Discovery g all a b 0 (fun _ => false) (fun _ => 0)
  | push {k : Nat} {v : Label n} {r : Fin n → Nat} (i : Fin n)
      (prev : Discovery g all a b k v r) (fresh : v i = false)
      (ok : b i = true ∨ (a i = true ∧ Pre g all (fun t => v t = true) i)) :
      Discovery g all a b (k+1) (put v i true) (put r i k)

theorem discovery_invariant (g : Graph n) (all : Bool) (a b : Label n)
    {k : Nat} {v : Label n} {r : Fin n → Nat} (d : Discovery g all a b k v r) :
    ∀ s, v s = true → r s < k ∧ (b s = true ∨ (a s = true ∧
      Pre g all (fun t => v t = true ∧ r t < r s) s)) := by
  induction d with
  | empty => simp
  | @push k v r i _ fresh ok ih =>
    intro s hs
    by_cases eq : s = i
    · subst s
      simp only [put, ite_true]
      refine ⟨Nat.lt_succ_self _, ok.imp_right ?_⟩
      intro hp
      refine ⟨hp.1, pre_mono g all i ?_ hp.2⟩
      intro t ht
      have ne : t ≠ i := fun e => by simp [e, fresh] at ht
      simp [ne, ht, (ih t ht).1]
    · simp only [put, eq, ite_false] at hs ⊢
      have old := ih s hs
      refine ⟨Nat.lt_succ_of_lt old.1, old.2.imp_right ?_⟩
      intro hp
      refine ⟨hp.1, pre_mono g all s ?_ hp.2⟩
      intro t ht
      have ne : t ≠ i := fun e => by simp [e, fresh] at ht
      simpa [ne] using ht

theorem discovery_checked (g : Graph n) (all : Bool) (a b : Label n)
    {k : Nat} {v : Label n} {r : Fin n → Nat} (d : Discovery g all a b k v r)
    (closed : ∀ s, b s = true ∨ (a s = true ∧ Pre g all (fun t => v t = true) s) →
      v s = true) : checkUntil g all a b v r = true := by
  apply List.all_eq_true.mpr
  intro s _
  apply (Bool.and_eq_true _ _).mpr
  constructor
  · cases h : (b s || (a s && preB g all v s)) with
    | false => rfl
    | true =>
      simp only [Bool.or_eq_true, Bool.and_eq_true, preB_spec] at h
      simp [closed s h]
  · cases hs : v s with
    | false => simp
    | true =>
      simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
        preB_spec, decide_eq_true_eq]
      exact (discovery_invariant g all a b d s hs).2

#print axioms eval_spec
#print axioms checkUntil_sound
#print axioms checkUntil_complete
#print axioms checkLabels_sound
#print axioms checkLabels_complete
#print axioms eu_path
#print axioms au_path
#print axioms eg_path
#print axioms ag_path
#print axioms discovery_checked
end BranchCTL
