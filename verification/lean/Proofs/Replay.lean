import Proofs.Lasso
/-!
Replay accepts a trace exactly if it is a fair run of the graph that violates
the formula. This is all that the theorem about `Violated` needs. It does not
depend on how the trace was found.
-/
open Aeneas Aeneas.Std Result Spec

namespace kernel.kernel

/-- A kernel trace part as steps. -/
def steps (v : alloc.vec.Vec (Usize × Usize)) : List Step :=
  v.val.map (fun x => (x.1.val, x.2.val))

/-- `l` is a path of the graph from `s` to `t`. -/
def Walk (g : Graph) : ℕ → List Step → ℕ → Prop
  | s, [], t => s = t
  | s, x :: r, t => x.1 = s ∧ IsStep g x ∧ Walk g (nth g.dst (edgeOf g x)) r t

theorem Walk.append {g : Graph} {l r : List Step} {s u t : ℕ} (h1 : Walk g s l u)
    (h2 : Walk g u r t) : Walk g s (l ++ r) t := by
  induction l generalizing s with
  | nil => simp only [Walk] at h1; subst h1; exact h2
  | cons x l ih => exact ⟨h1.1, h1.2.1, ih h1.2.2⟩

theorem Walk.unique {g : Graph} {l : List Step} {s t u : ℕ} (h1 : Walk g s l t)
    (h2 : Walk g s l u) : t = u := by
  induction l generalizing s with
  | nil => simp only [Walk] at h1 h2; omega
  | cons x l ih => exact ih h1.2.2 h2.2.2

theorem Walk.facts {g : Graph} {l : List Step} {s t : ℕ} (h : Walk g s l t) (hl : l ≠ []) :
    (l[0]!).1 = s ∧ (∀ x < l.length, IsStep g l[x]!) ∧
    (∀ x, x + 1 < l.length → (l[x + 1]!).1 = nth g.dst (edgeOf g l[x]!)) ∧
    nth g.dst (edgeOf g l[l.length - 1]!) = t := by
  induction l generalizing s with
  | nil => exact absurd rfl hl
  | cons y l ih =>
    obtain ⟨h1, h2, h3⟩ := h
    cases l with
    | nil =>
      simp only [Walk] at h3
      refine ⟨h1, fun x hx => ?_, fun x hx => by simp at hx, h3⟩
      have : x = 0 := by simpa using hx
      subst this; exact h2
    | cons z l =>
      obtain ⟨i1, i2, i3, i4⟩ := ih h3 (by simp)
      refine ⟨h1, fun x hx => ?_, fun x hx => ?_, by simpa using i4⟩
      · cases x with
        | zero => exact h2
        | succ x => simpa using i2 x (by simpa using hx)
      · cases x with
        | zero => simpa using i1
        | succ x => simpa using i3 x (by simpa using hx)

theorem GraphOk.edge_lt {g : Graph} (ok : GraphOk g) {x : Step} (h : IsStep g x) :
    edgeOf g x < g.dst.length := by
  obtain ⟨h1, h2⟩ := h
  have mono : ∀ d i, i + d ≤ states g → nth g.row i ≤ nth g.row (i + d) := by
    intro d
    induction d with
    | zero => intro i _; exact le_rfl
    | succ d ih => intro i hi; exact (ih i (by omega)).trans (ok.rows.mono (i + d) (by omega))
  have := mono (states g - (x.1 + 1)) (x.1 + 1) (by omega)
  rw [show x.1 + 1 + (states g - (x.1 + 1)) = states g by omega, ok.rows.last] at this
  simp only [edgeOf]; omega

theorem Walk.end_lt {g : Graph} (ok : GraphOk g) {l : List Step} {s t : ℕ} (h : Walk g s l t)
    (hs : s < states g) : t < states g := by
  induction l generalizing s with
  | nil => simp only [Walk] at h; omega
  | cons x l ih => exact ih h.2.2 (ok.rows.target _ (ok.edge_lt h.2.1))

@[step]
theorem member_loop_spec (v : alloc.vec.Vec Usize) (x i : Usize) :
    member_loop v x i ⦃ b => b = true ↔ ∃ j, i.val ≤ j ∧ j < v.length ∧ nth v j = x.val ⦄ := by
  unfold member_loop
  simp only []
  split
  · step as ⟨y, hy⟩
    split
    · simp; exact ⟨i.val, by grind⟩
    · step
      step as ⟨b, hb⟩
      rw [hb]
      constructor
      · rintro ⟨j, h1, h2⟩; exact ⟨j, by grind⟩
      · rintro ⟨j, h1, h2, h3⟩
        refine ⟨j, ?_, h2, h3⟩
        have : j ≠ i.val := by rintro rfl; grind
        scalar_tac
  · simp; intro j; scalar_tac
termination_by v.length - i.val
decreasing_by scalar_decr_tac

theorem steps_drop {v : alloc.vec.Vec (Usize × Usize)} {i : ℕ} (h : i < v.length) :
    (steps v).drop i = ((v.val[i]!).1.val, (v.val[i]!).2.val) :: (steps v).drop (i + 1) := by
  have h' : i < (steps v).length := by simpa [steps] using h
  rw [List.drop_eq_getElem_cons h']
  congr 1
  simp only [steps, List.getElem_map]
  rw [getElem!_pos v.val i h]

@[step]
theorem follow_loop_spec (g : Graph) (sts : alloc.vec.Vec (Usize × Usize)) (word : alloc.vec.Vec Usize)
    (s i : Usize) (ok : GraphOk g) (hs : s.val < states g) (hi : i.val ≤ sts.length)
    (hw : word.length ≤ 4000000000) :
    follow_loop g sts word s i ⦃ o w =>
      (∀ r, o = some r → Walk g s.val ((steps sts).drop i.val) r.val ∧ r.val < states g ∧
        w.length ≤ 4000000000 ∧
        w.val.map UScalar.val = word.val.map UScalar.val ++ ((steps sts).drop i.val).map (edgeOf g)) ∧
      (o = none → (¬ ∃ r, Walk g s.val ((steps sts).drop i.val) r) ∨
        4000000000 < word.length + (sts.length - i.val)) ⦄ := by
  unfold follow_loop
  simp only []
  have hrow := ok.rows.length
  split
  · have hlt : i.val < sts.length := by scalar_tac
    step as ⟨t, k, hx⟩
    have hd := steps_drop hlt
    rw [← hx] at hd
    simp only [] at hd
    split
    · simp only [WP.spec_ok, WP.uncurry', reduceCtorEq, false_implies, implies_true, true_and, forall_const]
      left; rintro ⟨r, h⟩
      rw [hd] at h
      have := h.1
      simp only [] at this
      grind
    · step as ⟨i2, h2⟩
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      have hm := ok.rows.mono s.val hs
      step as ⟨c, hc⟩
      split
      · simp only [WP.spec_ok, WP.uncurry', reduceCtorEq, false_implies, implies_true, true_and, forall_const]
        left; rintro ⟨r, h⟩
        rw [hd] at h
        have := h.2.1.2
        simp only [] at this
        grind
      · have hst : IsStep g (t.val, k.val) := by
          have : t.val = s.val := by grind
          refine ⟨by simp only []; omega, ?_⟩
          simp only [this]
          grind
        have he := ok.edge_lt hst
        have hts : t.val = s.val := by grind
        have heq : edgeOf g (t.val, k.val) = b.val + k.val := by simp only [edgeOf, hts, hb]
        split
        · simp only [WP.spec_ok, WP.uncurry', reduceCtorEq, false_implies, implies_true, true_and, forall_const]
          right; scalar_tac
        · have hsm := ok.edges
          step as ⟨e, he'⟩
          have hel : e.val < g.dst.length := by omega
          step as ⟨w1, hw1, hw2⟩
          step as ⟨s1, hs1⟩
          step as ⟨i7, hi7⟩
          have hs1' : s1.val < states g := by rw [hs1]; exact ok.rows.target _ hel
          step as ⟨o, w, h1, h2⟩
          have hdst : nth g.dst (edgeOf g (t.val, k.val)) = s1.val := by
            rw [heq, ← he', hs1]
          rw [hd, ← hi7]
          refine ⟨fun r hr => ?_, fun hn => ?_⟩
          · obtain ⟨p1, p2, p3, p4⟩ := h1 r hr
            refine ⟨⟨hts, hst, by rw [hdst]; exact p1⟩, p2, p3, ?_⟩
            rw [p4, hw1]
            simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
              List.singleton_append, heq, he']
          · rcases h2 hn with h | h
            · left; rintro ⟨r, _, _, h3⟩
              exact h ⟨r, by rwa [hdst] at h3⟩
            · right; omega
  · have : (steps sts).drop i.val = [] := by
      apply List.drop_eq_nil_of_le
      simp only [steps, List.length_map]; scalar_tac
    simp [this, Walk, hs, hw]
termination_by sts.length - i.val
decreasing_by scalar_decr_tac

/-- The trace is a run of the graph through a nonempty cycle. -/
structure IsLasso (g : Graph) (t : Trace) : Prop where
  start : ∃ i < g.roots.length, nth g.roots i = t.start.val
  nonempty : 0 < t.cycle.length
  joins : ∃ e, Walk g t.start.val (steps t.prefix) e ∧ Walk g e (steps t.cycle) e

theorem start_lt {g : Graph} (ok : GraphOk g) {s : ℕ}
    (h : ∃ i < g.roots.length, nth g.roots i = s) : s < states g := by
  obtain ⟨i, h1, h2⟩ := h
  rw [← h2]; exact ok.roots i h1

@[step]
theorem connected_spec (g : Graph) (t : Trace) (ok : GraphOk g) :
    connected g t ⦃ o => (∀ w, o = some w → IsLasso g t ∧
        w.val.map UScalar.val = (steps t.prefix ++ steps t.cycle).map (edgeOf g)) ∧
      (o = none → ¬ IsLasso g t ∨ 4000000000 < t.prefix.length + t.cycle.length) ⦄ := by
  unfold connected
  simp only []
  split
  · simp only [WP.spec_ok, reduceCtorEq, false_implies, implies_true, true_and, forall_const]
    left; intro h; have := h.nonempty; scalar_tac
  step as ⟨b, hb⟩
  split
  · have hroot : ∃ i < g.roots.length, nth g.roots i = t.start.val := by
      obtain ⟨j, _, h2, h3⟩ := hb.mp ‹_›
      exact ⟨j, h2, h3⟩
    have hs := start_lt ok hroot
    step as ⟨o, w, h1, h2⟩
    simp only [UScalar.ofNatCore_val_eq, List.drop_zero] at h1 h2
    split
    · simp only [WP.spec_ok, reduceCtorEq, false_implies, implies_true, true_and, forall_const]
      rcases h2 rfl with h | h
      · left; rintro ⟨_, _, e, p, _⟩; exact h ⟨e, p⟩
      · right; simp at h; scalar_tac
    · rename_i entry
      obtain ⟨p1, p2, p3, p4⟩ := h1 entry rfl
      step as ⟨o1, w1, h3, h4⟩
      simp only [UScalar.ofNatCore_val_eq, List.drop_zero] at h3 h4
      split
      · simp only [WP.spec_ok, reduceCtorEq, false_implies, implies_true, true_and, forall_const]
        rcases h4 rfl with h | h
        · left; rintro ⟨_, _, e, p, q⟩
          have := p.unique p1; subst this
          exact h ⟨_, q⟩
        · right
          have : w.length = t.prefix.length := by
            have := congrArg List.length p4
            simpa [steps] using this
          omega
      · rename_i e
        obtain ⟨q1, q2, q3, q4⟩ := h3 e rfl
        split
        · rename_i he
          simp only [WP.spec_ok, Option.some.injEq, reduceCtorEq, false_implies, and_true]
          rintro _ rfl
          refine ⟨⟨hroot, by scalar_tac, entry.val, p1, by rw [he] at q1; exact q1⟩, ?_⟩
          rw [q4, p4]; simp
        · rename_i he
          simp only [WP.spec_ok, reduceCtorEq, false_implies, implies_true, true_and, forall_const]
          left; rintro ⟨_, _, e', p, q⟩
          have := p.unique p1; subst this
          have := q.unique q1
          exact he (by scalar_tac)
  · simp only [WP.spec_ok, reduceCtorEq, false_implies, implies_true, true_and, forall_const]
    left; intro h
    obtain ⟨j, h1, h2⟩ := h.start
    exact absurd (hb.mpr ⟨j, by simp, h1, h2⟩) ‹_›

@[step]
theorem taken_in_loop_spec (c : Class) (word : alloc.vec.Vec Usize) (i : Usize)
    (hw : ∀ j < word.length, nth word j < c.taken.length) :
    taken_in_loop c word i ⦃ b => b = true ↔
      ∃ j, i.val ≤ j ∧ j < word.length ∧ bit c.taken (nth word j) ⦄ := by
  unfold taken_in_loop
  simp only []
  split
  · step as ⟨x, hx⟩
    have hb := hw i.val (by scalar_tac)
    step as ⟨b, hb'⟩
    split
    · simp; exact ⟨i.val, by grind⟩
    · step
      step as ⟨r, hr⟩
      rw [hr]
      constructor
      · rintro ⟨j, h1, h2⟩; exact ⟨j, by grind⟩
      · rintro ⟨j, h1, h2, h3⟩
        refine ⟨j, ?_, h2, h3⟩
        have : j ≠ i.val := by rintro rfl; grind
        scalar_tac
  · simp; intro j; scalar_tac
termination_by word.length - i.val
decreasing_by scalar_decr_tac

@[step]
theorem enabled_in_loop_spec (c : Class) (cyc : alloc.vec.Vec (Usize × Usize)) (value : Bool)
    (i : Usize) (hw : ∀ j < cyc.length, (cyc.val[j]!).1.val < c.enabled.length) :
    enabled_in_loop c cyc value i ⦃ b => b = true ↔
      ∃ j, i.val ≤ j ∧ j < cyc.length ∧ c.enabled.val[(cyc.val[j]!).1.val]! = value ⦄ := by
  unfold enabled_in_loop
  simp only []
  split
  · step as ⟨x1, x2, hx⟩
    have hb := hw i.val (by scalar_tac)
    rw [← hx] at hb
    simp only [] at hb
    step as ⟨b, hb'⟩
    split
    · simp; exact ⟨i.val, by grind⟩
    · step
      step as ⟨r, hr⟩
      rw [hr]
      constructor
      · rintro ⟨j, h1, h2⟩; exact ⟨j, by grind⟩
      · rintro ⟨j, h1, h2, h3⟩
        refine ⟨j, ?_, h2, h3⟩
        have : j ≠ i.val := by rintro rfl; grind
        scalar_tac
  · simp; intro j; scalar_tac
termination_by cyc.length - i.val
decreasing_by scalar_decr_tac

/-- Fairness of a class on the edges of a cycle. -/
def FairCycle (c : Class) (word : alloc.vec.Vec Usize) (lo : ℕ)
    (cyc : alloc.vec.Vec (Usize × Usize)) : Prop :=
  (∃ j, lo ≤ j ∧ j < word.length ∧ bit c.taken (nth word j)) ∨
  if c.strong then ¬ ∃ j < cyc.length, bit c.enabled (cyc.val[j]!).1.val
  else ∃ j < cyc.length, ¬ bit c.enabled (cyc.val[j]!).1.val

@[step]
theorem fair_class_spec (c : Class) (word : alloc.vec.Vec Usize) (lo : Usize)
    (cyc : alloc.vec.Vec (Usize × Usize))
    (h1 : ∀ j < word.length, nth word j < c.taken.length)
    (h2 : ∀ j < cyc.length, (cyc.val[j]!).1.val < c.enabled.length) :
    fair_class c word lo cyc ⦃ b => b = true ↔ FairCycle c word lo.val cyc ⦄ := by
  unfold fair_class FairCycle
  step as ⟨b, hb⟩
  split
  · simp; left; exact hb.mp ‹_›
  · have : ¬ ∃ j, lo.val ≤ j ∧ j < word.length ∧ bit c.taken (nth word j) := by
      rw [← hb]; assumption
    simp only [this, false_or]
    split
    · step as ⟨r, hr⟩
      simp only [bit, ← Bool.not_eq_true]
      simp only [UScalar.ofNatCore_val_eq, Nat.zero_le, true_and] at hr
      cases r <;> simp_all
    · step as ⟨r, hr⟩
      simp only [bit, Bool.not_eq_true]
      simpa using hr

@[step]
theorem fair_trace_loop_spec (fair : alloc.vec.Vec Class) (word : alloc.vec.Vec Usize) (lo : Usize)
    (cyc : alloc.vec.Vec (Usize × Usize)) (j : Usize)
    (h1 : ∀ i < fair.length, ∀ j < word.length, nth word j < (fair.val[i]!).taken.length)
    (h2 : ∀ i < fair.length, ∀ j < cyc.length, (cyc.val[j]!).1.val < (fair.val[i]!).enabled.length) :
    fair_trace_loop fair word lo cyc j ⦃ b => b = true ↔
      ∀ i, j.val ≤ i → i < fair.length → FairCycle (fair.val[i]!) word lo.val cyc ⦄ := by
  unfold fair_trace_loop
  simp only []
  split
  · have hlt : j.val < fair.length := by scalar_tac
    step as ⟨c, hc⟩
    step as ⟨b, hb⟩
    split
    · step
      step
      grind
    · simp; exact ⟨j.val, by grind⟩
  · simp; intro i; scalar_tac
termination_by fair.length - j.val
decreasing_by scalar_decr_tac

/-! ### Truth rows -/

/-- `rows` holds the truth of the first entries at every position of the word. -/
def RowsTrue (V : ℕ → ℕ → Prop) (n lo : ℕ) (rows : alloc.vec.Vec (alloc.vec.Vec Bool)) : Prop :=
  ∀ i < rows.length, (rows.val[i]!).length = n ∧
    ∀ t, V i t ↔ bit (rows.val[i]!) (pos n lo t)

@[step]
theorem node_row_spec (f : Formula) (i : Usize) (word : alloc.vec.Vec Usize) (lo : Usize)
    (rows : alloc.vec.Vec (alloc.vec.Vec Bool)) (edges : ℕ) (V : ℕ → ℕ → Prop)
    (ok : FormulaOk f edges) (hlo : lo.val < word.length)
    (hw : ∀ j < word.length, nth word j < edges)
    (sem : Sem f.nodes.val (fun a t => bit (f.atoms.val[a]!) (nth word (pos word.length lo.val t))) V)
    (hi : i.val < f.nodes.length) (hr : rows.length = i.val)
    (rt : RowsTrue V word.length lo.val rows) :
    node_row f i word lo rows ⦃ r => r.length = word.length ∧
      ∀ t, V i.val t ↔ bit r (pos word.length lo.val t) ⦄ := by
  unfold node_row
  step as ⟨n, hn⟩
  have hok := ok.nodes i.val hi
  have hs := sem i.val hi
  rw [← hn] at hok hs
  have hp := fun t => pos_lt (t := t) hlo
  cases n with
  | Const v =>
    simp only [SemAt] at hs ⊢
    step as ⟨r, h1, h2⟩
    refine ⟨by simpa using h2, fun t => ?_⟩
    rw [hs, bit, h1, Vec.getElem!_replicate, ite_eq_left (by simpa using hp t)]
  | Atom a =>
    simp only [NodeOk, SemAt] at hok hs ⊢
    step as ⟨v, hv⟩
    have := ok.atoms a.val hok
    step as ⟨r, h1, h2⟩
    refine ⟨h1, fun t => ?_⟩
    simp only [bit] at hs ⊢
    rw [hs, h2 _ (hp t), hv]
  | Not a =>
    simp only [NodeOk, SemAt] at hok hs ⊢
    step as ⟨v, hv⟩
    obtain ⟨l1, r1⟩ := rt a.val (by omega)
    rw [← hv] at l1 r1
    step as ⟨r, h1, h2⟩
    refine ⟨by omega, fun t => ?_⟩
    rw [hs, r1, bit, bit, h2 _ (by rw [l1]; exact hp t)]; simp
  | And a b =>
    simp only [NodeOk, SemAt] at hok hs ⊢
    step as ⟨v, hv⟩
    step as ⟨w, hw'⟩
    obtain ⟨l1, r1⟩ := rt a.val (by omega)
    obtain ⟨l2, r2⟩ := rt b.val (by omega)
    rw [← hv] at l1 r1
    rw [← hw'] at l2 r2
    step as ⟨r, h1, h2⟩
    refine ⟨by omega, fun t => ?_⟩
    rw [hs, r1, r2, bit, bit, bit, h2 _ (by rw [l1]; exact hp t)]; simp
  | Or a b =>
    simp only [NodeOk, SemAt] at hok hs ⊢
    step as ⟨v, hv⟩
    step as ⟨w, hw'⟩
    obtain ⟨l1, r1⟩ := rt a.val (by omega)
    obtain ⟨l2, r2⟩ := rt b.val (by omega)
    rw [← hv] at l1 r1
    rw [← hw'] at l2 r2
    step as ⟨r, h1, h2⟩
    refine ⟨by omega, fun t => ?_⟩
    rw [hs, r1, r2, bit, bit, bit, h2 _ (by rw [l1]; exact hp t)]; simp
  | Next a =>
    simp only [NodeOk, SemAt] at hok hs ⊢
    step as ⟨v, hv⟩
    obtain ⟨l1, r1⟩ := rt a.val (by omega)
    rw [← hv] at l1 r1
    step as ⟨r, h1, h2⟩
    refine ⟨by omega, fun t => ?_⟩
    rw [hs, r1, bit, bit, h2 _ (by rw [l1]; exact hp t), l1, pos_succ hlo]
  | Until a b =>
    simp only [NodeOk, SemAt] at hok hs ⊢
    step as ⟨v, hv⟩
    step as ⟨w, hw'⟩
    obtain ⟨l1, r1⟩ := rt a.val (by omega)
    obtain ⟨l2, r2⟩ := rt b.val (by omega)
    rw [← hv] at l1 r1
    rw [← hw'] at l2 r2
    step as ⟨r, h1, h2⟩
    refine ⟨by omega, fun t => ?_⟩
    have := fix_pos hlo false (fun j => v.val[j]! = true) (fun j => w.val[j]! = true) t
    rw [hs, bit, h2 _ (by rw [l1]; exact hp t), l1, this]
    simp only [r1, r2, bit, Bool.false_eq_true, ite_false]
  | Release a b =>
    simp only [NodeOk, SemAt] at hok hs ⊢
    step as ⟨v, hv⟩
    step as ⟨w, hw'⟩
    obtain ⟨l1, r1⟩ := rt a.val (by omega)
    obtain ⟨l2, r2⟩ := rt b.val (by omega)
    rw [← hv] at l1 r1
    rw [← hw'] at l2 r2
    step as ⟨r, h1, h2⟩
    refine ⟨by omega, fun t => ?_⟩
    have := fix_pos hlo true (fun j => v.val[j]! = true) (fun j => w.val[j]! = true) t
    simp only [ite_true] at this
    rw [hs, bit, h2 _ (by rw [l1]; exact hp t), l1, this]
    simp only [r1, r2, bit, ite_true]

@[step]
theorem holds_loop_spec (f : Formula) (word : alloc.vec.Vec Usize) (lo : Usize)
    (rows : alloc.vec.Vec (alloc.vec.Vec Bool)) (i : Usize) (edges : ℕ) (V : ℕ → ℕ → Prop)
    (ok : FormulaOk f edges) (hlo : lo.val < word.length)
    (hw : ∀ j < word.length, nth word j < edges)
    (sem : Sem f.nodes.val (fun a t => bit (f.atoms.val[a]!) (nth word (pos word.length lo.val t))) V)
    (hi : i.val ≤ f.nodes.length) (hr : rows.length = i.val)
    (rt : RowsTrue V word.length lo.val rows) :
    holds_loop f word lo rows i ⦃ r rows' => r = f.root ∧ rows'.length = f.nodes.length ∧
      RowsTrue V word.length lo.val rows' ⦄ := by
  unfold holds_loop
  simp only []
  split
  · have hlt : i.val < f.nodes.length := by scalar_tac
    step with node_row_spec f i word lo rows edges V ok hlo hw sem hlt hr rt as ⟨r, h1, h2⟩
    step as ⟨rows1, h3, h4⟩
    step as ⟨i2, hi2⟩
    step with holds_loop_spec f word lo rows1 i2 edges V ok hlo hw sem as ⟨a, b, h5, h6, h7⟩
    · intro k hk
      rw [h3, Vec.getElem!_push]
      split
      · exact rt k (by assumption)
      · have : k = rows.val.length := by
          have : rows.length = rows.val.length := rfl
          omega
        rw [ite_eq_left this]
        have : k = i.val := by rw [this]; exact hr
        subst this
        exact ⟨h1, h2⟩
    exact ⟨h5, h6, h7⟩
  · simp only [WP.spec_ok]
    exact ⟨rfl, by scalar_tac, rt⟩
termination_by f.nodes.length - i.val
decreasing_by scalar_decr_tac

@[step]
theorem holds_spec (f : Formula) (word : alloc.vec.Vec Usize) (lo : Usize) (edges : ℕ)
    (V : ℕ → ℕ → Prop) (ok : FormulaOk f edges) (hlo : lo.val < word.length)
    (hw : ∀ j < word.length, nth word j < edges)
    (sem : Sem f.nodes.val (fun a t => bit (f.atoms.val[a]!) (nth word (pos word.length lo.val t))) V) :
    holds f word lo ⦃ b => b = true ↔ V f.root.val 0 ⦄ := by
  unfold holds
  step with holds_loop_spec f word lo _ 0#usize edges V ok hlo hw sem as ⟨r, rows, h1, h2, h3⟩
  · intro k hk; simp at hk
  have := ok.root
  subst h1
  step as ⟨v, hv⟩
  obtain ⟨h4, h5⟩ := h3 f.root.val (by omega)
  rw [← hv] at h4 h5
  step as ⟨b, hb⟩
  rw [h5, pos_of_lt (by omega), bit, hb]

end kernel.kernel
