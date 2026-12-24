import BranchCTL

/-!
A mathematical machine for the reverse-edge loop in Graph::ctl_until.
Lists represent the Rust stack top first. The proof is for a completed
graph and an uninterrupted search. Indexing, arithmetic and storage use
Lean's finite types and naturals, not a translation of machine code.
-/
namespace BranchCTL.Worklist
variable {n : Nat}

/-- The inverse graph retains one occurrence per forward edge. -/
def reverse (g : Graph n) (t : Fin n) : List (Fin n) :=
  (List.finRange n).flatMap fun s => List.replicate ((g s).count t) s

def Inverse (g rev : Graph n) : Prop :=
  ∀ t i, (rev t).count i = (g i).count t

private theorem once {xs : List (Fin n)} (nd : xs.Nodup) (i : Fin n) : xs.count i ≤ 1 := by
  induction xs with
  | nil => simp
  | cons t xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    by_cases eq : t = i
    · subst t
      simp [List.count_eq_zero_of_not_mem fresh]
    · rw [List.count_cons_of_ne eq]
      exact ih tail

theorem reverse_ok (g : Graph n) : Inverse g (reverse g) := by
  intro t i
  have mult (xs : List (Fin n)) :
      (xs.flatMap (fun s => List.replicate ((g s).count t) s)).count i =
        xs.count i * (g i).count t := by
    induction xs with
    | nil => simp
    | cons s xs ih =>
      by_cases h : s = i
      · subst s
        simp [List.count_append, ih, Nat.add_mul, Nat.add_comm]
      · simp [List.count_append, ih, List.count_cons_of_ne h, List.count_replicate, h]
  have h1 := once (List.nodup_finRange n) i
  have h2 := List.count_pos_iff.mpr (List.mem_finRange i)
  have he : (List.finRange n).count i = 1 := by omega
  simp [reverse, mult, he]

def threshold (g : Graph n) (all : Bool) (s : Fin n) : Nat :=
  if all then (g s).length else 1

structure Machine (n : Nat) where
  result : Label n
  rank : Fin n → Nat
  work : List (Fin n)
  needed : Fin n → Nat
  discovery : Nat

def init (g : Graph n) (all : Bool) (b : Label n) : Machine n :=
  ⟨b, fun _ => 0, ((List.finRange n).filter b).reverse, threshold g all, 0⟩

def push (x : Machine n) (i : Fin n) : Machine n :=
  ⟨put x.result i true, put x.rank i (x.discovery + 1), i :: x.work,
    put x.needed i 0, x.discovery + 1⟩

def tick (a : Label n) (x : Machine n) (i : Fin n) : Machine n :=
  if x.result i || !a i then x
  else if x.needed i - 1 = 0 then push x i
  else {x with needed := put x.needed i (x.needed i - 1)}

/-- Marked and already popped, including the vertex currently being scanned. -/
def popped (x : Machine n) (i : Fin n) : Bool :=
  x.result i && !x.work.contains i

def hits (g : Graph n) (x : Machine n) (i : Fin n) : Nat :=
  ((g i).filter (popped x)).length

def progress (x : Machine n) : Nat :=
  ((List.finRange n).filter (popped x)).length

/-- The remaining reverse edges compensate for the current vertex being
counted as popped before its predecessor list has been completely scanned.
The equation is per *occurrence*, not just per distinct predecessor. -/
structure Inv (g : Graph n) (all : Bool) (a b : Label n)
    (x : Machine n) (remaining : List (Fin n)) : Prop where
  unique : ∀ i, x.work.count i ≤ 1
  pending : ∀ i ∈ x.work, x.result i = true
  goals : ∀ i, b i = true → x.result i = true
  justify : ∀ i, x.result i = true → x.rank i ≤ x.discovery ∧
    (b i = true ∨ (a i = true ∧ Pre g all (fun t => x.result t = true ∧ x.rank t < x.rank i) i))
  counter : ∀ i, x.result i = false → a i = true → 0 < x.needed i ∧
    x.needed i + hits g x i = threshold g all i + remaining.count i

private theorem init_popped (g : Graph n) (all : Bool) (b : Label n) :
    popped (init g all b) = fun _ => false := by
  funext i
  cases h : b i <;> simp [popped, init, h]

theorem init_ok (g : Graph n) (total : Total g) (all : Bool) (a b : Label n) :
    Inv g all a b (init g all b) [] := by
  constructor
  · intro i
    unfold init
    rw [List.count_reverse]
    exact once (List.Nodup.sublist List.filter_sublist (List.nodup_finRange n)) i
  · simp [init]
  · exact fun _ h => h
  · exact fun _ h => ⟨Nat.le_refl _, .inl h⟩
  · intro i _ _
    have pos : 0 < threshold g all i := by
      cases all
      · exact Nat.zero_lt_succ _
      · exact List.length_pos_iff_exists_mem.mpr (total i)
    simp only [hits, init_popped]
    simpa [init] using pos

private theorem pop_delta (x : Machine n) (t : Fin n) (tail : List (Fin n))
    (work : x.work = t :: tail) (mark : x.result t = true) (fresh : t ∉ tail)
    (xs : List (Fin n)) :
    (xs.filter (popped {x with work := tail})).length =
      (xs.filter (popped x)).length + xs.count t := by
  induction xs with
  | nil => simp
  | cons s xs ih =>
    by_cases eq : s = t
    · subst s
      have after : popped {x with work := tail} t = true := by simp [popped, fresh, mark]
      have before : popped x t = false := by simp [popped, work]
      simp [after, before, ih, Nat.add_assoc]
    · have same : popped {x with work := tail} s = popped x s := by simp [popped, work, eq]
      rw [List.filter_cons, List.filter_cons, List.count_cons_of_ne eq, same]
      cases popped x s <;> simp [ih, Nat.add_right_comm]

theorem pop_ok {g rev : Graph n} {all : Bool} {a b : Label n} {x : Machine n}
    (hr : Inverse g rev) (h : Inv g all a b x []) {t : Fin n} {tail : List (Fin n)}
    (work : x.work = t :: tail) :
    Inv g all a b {x with work := tail} (rev t) ∧
    progress x < progress {x with work := tail} := by
  have uniq := h.unique t
  rw [work, List.count_cons_self] at uniq
  have fresh := List.count_eq_zero.mp (show tail.count t = 0 by omega)
  have mark := h.pending t (by simp [work])
  have delta := pop_delta x t tail work mark fresh
  constructor
  · constructor
    · intro i
      have u := h.unique i
      rw [work, List.count_cons] at u
      exact Nat.le_trans (Nat.le_add_right _ _) u
    · exact fun i hi => h.pending i (by simp [work, hi])
    · exact h.goals
    · exact h.justify
    · intro i hn ha
      obtain ⟨pos, eq⟩ := h.counter i hn ha
      refine ⟨pos, ?_⟩
      simp only [List.count_nil, Nat.add_zero] at eq
      unfold hits at *
      rw [delta, hr, ← Nat.add_assoc]
      exact congrArg (· + _) eq
  · unfold progress
    rw [delta]
    have := List.count_pos_iff.mpr (List.mem_finRange t)
    omega

private theorem push_popped (x : Machine n) (i : Fin n) (hn : x.result i = false) :
    popped (push x i) = popped x := by
  funext t
  by_cases eq : t = i
  · subst t
    simp [popped, push, hn]
  · simp [popped, push, put, eq]

private theorem reached (g : Graph n) (all : Bool) (x : Machine n) (i : Fin n)
    (enough : threshold g all i ≤ hits g x i) :
    Pre g all (fun t => popped x t = true) i := by
  cases all with
  | false => exact List.length_filter_pos_iff.mp enough
  | true =>
    exact List.length_filter_eq_length_iff.mp (Nat.le_antisymm (List.length_filter_le _ _) enough)

private theorem strengthen {g : Graph n} {all : Bool} {p q : Pred n} {i : Fin n}
    (hp : Pre g all p i) (f : ∀ t, p t → q t) : Pre g all q i := by
  cases all with
  | false =>
    obtain ⟨t, ht, h⟩ := hp
    exact ⟨t, ht, f t h⟩
  | true => exact fun t ht => f t (hp t ht)

theorem push_ok {g : Graph n} {all : Bool} {a b : Label n} {x : Machine n}
    {i : Fin n} {rem : List (Fin n)} (h : Inv g all a b x (i :: rem))
    (hn : x.result i = false) (ha : a i = true) (last : x.needed i - 1 = 0) :
    Inv g all a b (push x i) rem := by
  obtain ⟨pos, eq⟩ := h.counter i hn ha
  rw [List.count_cons_self] at eq
  have enough : threshold g all i ≤ hits g x i := by omega
  have fresh : i ∉ x.work := fun hi => by have := h.pending i hi; simp [hn] at this
  have keep (t : Fin n) (ht : x.result t = true) :
      (push x i).result t = true ∧ (push x i).rank t = x.rank t := by
    have ne : t ≠ i := fun e => by simp [e, hn] at ht
    simp [push, put, ne, ht]
  constructor
  · intro t
    by_cases e : i = t
    · subst t
      simp [push, List.count_eq_zero_of_not_mem fresh]
    · simpa only [push, List.count_cons_of_ne e] using h.unique t
  · intro t ht
    rcases List.mem_cons.mp ht with e | prev
    · simp [push, put, e]
    · exact (keep t (h.pending t prev)).1
  · exact fun t ht => (keep t (h.goals t ht)).1
  · intro t ht
    by_cases e : t = i
    · subst t
      have rk : (push x i).rank i = x.discovery + 1 := by simp [push, put]
      rw [rk]
      refine ⟨Nat.le_refl _, .inr ⟨ha, ?_⟩⟩
      apply strengthen (reached g all x i enough)
      intro s hp
      have mark := (Bool.and_eq_true _ _ |>.mp hp).1
      exact ⟨(keep s mark).1, (keep s mark).2 ▸ Nat.lt_succ_of_le (h.justify s mark).1⟩
    · have mark : x.result t = true := by simpa [push, put, e] using ht
      rw [(keep t mark).2]
      obtain ⟨bound, prev⟩ := h.justify t mark
      refine ⟨Nat.le.step bound, prev.imp_right ?_⟩
      intro hp
      refine ⟨hp.1, strengthen hp.2 ?_⟩
      intro s hs
      rw [(keep s hs.1).2]
      exact ⟨(keep s hs.1).1, hs.2⟩
  · intro t ht guard
    have ne : i ≠ t := fun e => by simp [push, put, e] at ht
    have old : x.result t = false := by simpa [push, put, Ne.symm ne] using ht
    have inv := h.counter t old guard
    rw [List.count_cons_of_ne ne] at inv
    simp only [hits, push_popped x i hn]
    simpa only [push, put, Ne.symm ne, ite_false, hits] using inv

theorem tick_ok {g : Graph n} {all : Bool} {a b : Label n} {x : Machine n}
    {i : Fin n} {rem : List (Fin n)} (h : Inv g all a b x (i :: rem)) :
    Inv g all a b (tick a x i) rem ∧ progress (tick a x i) = progress x := by
  unfold tick
  split
  · rename_i skip
    refine ⟨⟨h.unique, h.pending, h.goals, h.justify, ?_⟩, rfl⟩
    intro t hn ha
    have ne : i ≠ t := fun e => by simp [e, hn, ha] at skip
    simpa only [List.count_cons_of_ne ne] using h.counter t hn ha
  · rename_i use
    have hn : x.result i = false := by
      cases e : x.result i <;> simp_all only [Bool.true_or, Bool.false_or, not_true_eq_false]
    have ha : a i = true := by
      cases e : a i <;> simp_all only [Bool.not_false, Bool.or_true, not_true_eq_false]
    split
    · rename_i last
      exact ⟨push_ok h hn ha last, by simp [progress, push_popped x i hn]⟩
    · rename_i more
      refine ⟨⟨h.unique, h.pending, h.goals, h.justify, ?_⟩, rfl⟩
      intro t ht hg
      have inv := h.counter t ht hg
      by_cases eq : i = t
      · subst t
        rw [List.count_cons_self] at inv
        change 0 < put x.needed i (x.needed i - 1) i ∧
          put x.needed i (x.needed i - 1) i + hits g x i = threshold g all i + rem.count i
        simp only [put, ite_true]
        omega
      · rw [List.count_cons_of_ne eq] at inv
        change 0 < put x.needed i (x.needed i - 1) t ∧
          put x.needed i (x.needed i - 1) t + hits g x t = threshold g all t + rem.count t
        simpa only [put, Ne.symm eq, ite_false] using inv

theorem scan_ok {g : Graph n} {all : Bool} {a b : Label n} {x : Machine n}
    {rem : List (Fin n)} (h : Inv g all a b x rem) :
    Inv g all a b (rem.foldl (tick a) x) [] ∧
    progress (rem.foldl (tick a) x) = progress x := by
  induction rem generalizing x with
  | nil => exact ⟨h,rfl⟩
  | cons i rem ih =>
    obtain ⟨next, eq⟩ := tick_ok h
    obtain ⟨done, last⟩ := ih next
    exact ⟨done, last.trans eq⟩

def run (rev : Graph n) (a : Label n) : Nat → Machine n → Machine n
  | 0, x => x
  | fuel+1, x =>
    match x.work with
    | [] => x
    | t :: tail =>
      run rev a fuel ((rev t).foldl (tick a) {x with work := tail})

theorem finishes {g rev : Graph n} {all : Bool} {a b : Label n} {x : Machine n}
    (hr : Inverse g rev) (h : Inv g all a b x []) (fuel : Nat)
    (enough : n ≤ progress x + fuel) :
    Inv g all a b (run rev a fuel x) [] ∧ (run rev a fuel x).work = [] := by
  induction fuel generalizing x with
  | zero =>
    refine ⟨h, ?_⟩
    cases hw : x.work with
    | nil => exact hw
    | cons t tail =>
      have lt := (pop_ok hr h hw).2
      have ub : progress {x with work := tail} ≤ n := by
        unfold progress
        exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_finRange)
      omega
  | succ fuel ih =>
    rw [run]
    cases hw : x.work with
    | nil => exact ⟨h, hw⟩
    | cons t tail =>
      obtain ⟨next, lt⟩ := pop_ok hr h hw
      obtain ⟨after, eq⟩ := scan_ok next
      exact ih after (by omega)

theorem checked {g : Graph n} {all : Bool} {a b : Label n} {x : Machine n}
    (h : Inv g all a b x []) (empty : x.work = []) :
    checkUntil g all a b x.result x.rank = true := by
  apply List.all_eq_true.mpr
  intro i _
  apply (Bool.and_eq_true _ _).mpr
  constructor
  · cases hm : x.result i with
    | true => simp
    | false =>
      have goal : b i = false := by
        cases e : b i with
        | false => rfl
        | true => have := h.goals i e; simp [hm] at this
      cases ha : a i with
      | false => simp [goal]
      | true =>
        obtain ⟨pos, eq⟩ := h.counter i hm ha
        rw [List.count_nil, Nat.add_zero] at eq
        have lt : hits g x i < threshold g all i := by omega
        have pop : popped x = x.result := by funext t; simp [popped, empty]
        unfold hits at lt
        rw [pop] at lt
        have bad : ¬ preB g all x.result i = true := by
          intro hp
          cases all with
          | false =>
            have hit : 0 < ((g i).filter x.result).length :=
              List.length_filter_pos_iff.mpr ((preB_spec _ _ _ _).mp hp)
            exact Nat.not_le.mpr lt hit
          | true =>
            have hit := List.length_filter_eq_length_iff.mpr ((preB_spec _ _ _ _).mp hp)
            exact Nat.ne_of_lt lt hit
        simp [goal, bad]
  · cases hm : x.result i with
    | false => simp
    | true =>
      simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true,
        preB_spec, decide_eq_true_eq]
      exact (h.justify i hm).2

def solve (g : Graph n) (all : Bool) (a b : Label n) : Machine n :=
  run (reverse g) a n (init g all b)

theorem solve_checked (g : Graph n) (total : Total g) (all : Bool) (a b : Label n) :
    checkUntil g all a b (solve g all a b).result (solve g all a b).rank = true := by
  obtain ⟨h, empty⟩ := finishes (reverse_ok g) (init_ok g total all a b) n (by omega)
  exact checked h empty

theorem solve_correct (g : Graph n) (total : Total g) (all : Bool)
    (a b : Label n) (s : Fin n) :
    (solve g all a b).result s = true ↔
      Until g all (fun t => a t = true) (fun t => b t = true) s :=
  checkUntil_sound _ _ _ _ _ _ (solve_checked g total all a b) s

/-- The checked machine and independent bounded iteration agree. -/
theorem solve_eq_approx (g : Graph n) (total : Total g) (all : Bool)
    (a b : Label n) : (solve g all a b).result = approx g all a b n := by
  funext s
  exact Bool.eq_iff_iff.mpr ((solve_correct g total all a b s).trans
    (approx_spec g all a b s).symm)

section
-- One self-loop stops AU but not EU. Vertex 1 has two parallel edges to
-- the goal, so reaching it requires two decrements in one reverse scan.
private def sample : Graph 3 := fun s =>
  if s == 0 then [0, 1] else if s == 1 then [2, 2] else [2]

private def sampleRun (all : Bool) := solve sample all (fun _ => true) (fun i => i == 2)

example : (List.finRange 3).map (sampleRun true).result = [false, true, true] := by decide
example : (List.finRange 3).map (sampleRun false).result = [true, true, true] := by decide
example : (List.finRange 3).map (sampleRun true).needed = [1, 0, 1] := by decide
example : (List.finRange 3).map (sampleRun false).rank = [2, 1, 0] := by decide
example : (sampleRun true).work = [] := by decide
example : (sampleRun false).work = [] := by decide
end

#print axioms reverse_ok
#print axioms solve_eq_approx
#print axioms tick_ok
#print axioms finishes
#print axioms solve_checked
#print axioms solve_correct
end BranchCTL.Worklist
