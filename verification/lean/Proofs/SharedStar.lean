import Proofs.BranchStar

/-!
# Checking the shared-product rows against a kernel transcript

The shared search may propose any vector. The extracted comparison checks
its size and every element before that row is used in another query.
The hypotheses relate the calls actually made, the row returned to the
caller, and the conclusive kernel evidence to the mathematical query.
No correctness assumption about the SCC search or its witnesses is needed.
-/
open Aeneas Aeneas.Std Result Spec
attribute [-simp] List.getElem!_eq_getElem?_getD

namespace kernel.shared_step

theorem agrees_loop_spec (a b : alloc.vec.Vec Bool) (i : Usize) (hl : a.length = b.length)
    (h : ∀ j < i.val, a.val[j]! = b.val[j]!) :
    agrees_loop a b i ⦃ r => r = true → a = b ⦄ := by
  unfold agrees_loop
  simp only []
  split
  · step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    split
    · simp
    · have hxy : x = y := by
        have := ‹¬ (x != y) = true›
        by_contra hne; exact this (by simp only [bne_iff_ne]; exact hne)
      step as ⟨j, hj⟩
      refine agrees_loop_spec a b j hl (fun k hk => ?_)
      rcases Nat.lt_or_ge k i.val with hlt | hge
      · exact h k hlt
      · have : k = i.val := by omega
        subst this; rw [← hx, ← hy, hxy]
  · simp only [WP.spec_ok, forall_const]
    have hi : a.length ≤ i.val := by scalar_tac
    apply alloc.vec.Vec.ext
    apply List.ext_getElem hl
    intro j h1 h2
    have := h j (lt_of_lt_of_le h1 hi)
    rwa [getElem!_pos a.val j h1, getElem!_pos b.val j h2] at this
termination_by a.length - i.val
decreasing_by scalar_decr_tac

theorem agrees_spec (a b : alloc.vec.Vec Bool) (n : Usize) :
    agrees a b n ⦃ r => r = true → a = b ∧ a.length = n.val ⦄ := by
  unfold agrees
  simp only []
  split
  · simp
  split
  · simp
  have hl : a.length = b.length := by scalar_tac
  have hn : a.length = n.val := by scalar_tac
  refine WP.spec_mono (agrees_loop_spec a b 0#usize hl (fun j hj => by simp at hj)) ?_
  exact fun _ eq yes => ⟨eq yes, hn⟩

theorem accepted {a b : alloc.vec.Vec Bool} {n : Usize} (h : agrees a b n = Result.ok true) :
    a = b ∧ a.length = n.val := by
  have hp := agrees_spec a b n
  rw [h] at hp
  simp only [WP.spec_ok] at hp
  exact hp trivial

end kernel.shared_step

namespace SharedStar
open BranchStar

variable {G : TS} {D : Domain G} {F : List Fairness} {o : Oracle}

/-- A batched proof depends on the labels of its own candidate states only. -/
theorem change_labels {φ : LTL} {labels newLabels : ℕ → Bool} {R : ℕ → Prop}
    (h : Batch G F φ labels R) (agree : ∀ i, R i → newLabels i = labels i) :
    Batch G F φ newLabels R := by
  induction h with
  | empty done => exact .empty done
  | finish last zero =>
    exact .finish last (fun i hi => (agree i hi).trans (zero i hi))
  | @step R s hit one rest ih =>
    have hs : R s := by
      rcases hit with search | replay
      · exact (batch_reply_sound search).1
      · exact (recorded_positive_sound replay).1
    exact .step hit ((agree s hs).trans one) (ih fun i hi => agree i hi.1)

/-- One gate acceptance and a valid reference transcript for the same
flattened formula and all vertices in the supplied graph. -/
def Row (D : Domain G) (F : List Fairness) (o : Oracle) (φ : LTL) : Prop :=
  ∃ (shared reference : alloc.vec.Vec Bool) (n : Usize),
    (∀ i, D.member i ↔ i < n.val) ∧
    (∀ i, D.member i → o φ i = shared.val[i]!) ∧
    kernel.shared_step.agrees shared reference n = Result.ok true ∧
    Batch G F φ (fun i => reference.val[i]!) D.member

theorem row_checked {φ : LTL} (h : Row D F o φ) : Table D F o φ := by
  obtain ⟨shared, reference, n, _, read, pass, proof⟩ := h
  obtain ⟨eq, _⟩ := kernel.shared_step.accepted pass
  subst reference
  exact .inr (change_labels proof read)

/-- Each quantifier requires a separate comparison, even if the outer
formula is insensitive to its value. -/
def PathRowsBy (o : Oracle) (row : LTL → Prop) : BranchStar.Path → Prop
  | .atom _ => True
  | .neg a | .next a => PathRowsBy o row a
  | .conj a b | .disj a b | .until a b | .release a b => PathRowsBy o row a ∧ PathRowsBy o row b
  | .ex a => PathRowsBy o row a ∧ row (flatten o a)

def StateRowsBy (o : Oracle) (row : LTL → Prop) : BranchStar.State → Prop
  | .atom _ => True
  | .neg a => StateRowsBy o row a
  | .conj a b | .disj a b => StateRowsBy o row a ∧ StateRowsBy o row b
  | .ex a => PathRowsBy o row (.ex a)

abbrev PathRows (D : Domain G) (F : List Fairness) (o : Oracle) :=
  PathRowsBy o (Row D F o)

abbrev StateRows (D : Domain G) (F : List Fairness) (o : Oracle) :=
  StateRowsBy o (Row D F o)

theorem path_checked {a : BranchStar.Path} (h : PathRows D F o a) : Ready D F o a := by
  induction a with
  | atom => trivial
  | neg a ih | next a ih => exact ih h
  | conj a b ia ib | disj a b ia ib | «until» a b ia ib | release a b ia ib =>
    exact ⟨ia h.1, ib h.2⟩
  | ex a ih => exact ⟨ih h.1, row_checked h.2⟩

theorem state_checked {a : BranchStar.State} (h : StateRows D F o a) : Checked D F o a := by
  induction a with
  | atom => trivial
  | neg a ih => exact ih h
  | conj a b ia ib | disj a b ia ib => exact ⟨ia h.1, ib h.2⟩
  | ex a => exact path_checked (a := .ex a) h

theorem label_sound {a : BranchStar.State} (h : StateRows D F o a) (s : ℕ) (hs : D.member s) :
    label o a s = true ↔ satisfies G F a s :=
  label_correct (state_checked h) s hs

def FeasibleRows (D : Domain G) (F : List Fairness) (o : Oracle) : Prop :=
  Row D F o (.const true) ∨
    (F = [] ∧ (∀ u, D.member u → 0 < G.deg u) ∧ ∀ u, D.member u → o (.const true) u = true)

theorem feasible_checked (h : FeasibleRows D F o) : Feasibility D F o :=
  h.imp_left row_checked

theorem initial_sound {a : BranchStar.State} (h : StateRows D F o a) (hf : FeasibleRows D F o) :
    ((∀ s, G.initial s → o (.const true) s = true ∧ label o a s = true) ↔
      ∀ s, G.initial s → (∃ ρ, FairFrom G F s ρ) ∧ satisfies G F a s) ∧
    ((∃ s, G.initial s ∧ o (.const true) s = true ∧ label o a s ≠ true) ↔
      ∃ s, G.initial s ∧ (∃ ρ, FairFrom G F s ρ) ∧ ¬ satisfies G F a s) :=
  initial_results (state_checked h) (feasible_checked hf)

theorem infeasible_sound {a : BranchStar.State} (h : StateRows D F o a) (hf : FeasibleRows D F o) :
    ((∃ s, G.initial s ∧ o (.const true) s ≠ true) ∧
      ¬ ∃ s, G.initial s ∧ o (.const true) s = true ∧ label o a s ≠ true) ↔
    ((∃ s, G.initial s ∧ ¬ ∃ ρ, FairFrom G F s ρ) ∧
      ¬ ∃ s, G.initial s ∧ (∃ ρ, FairFrom G F s ρ) ∧ ¬ satisfies G F a s) :=
  no_fair_behavior_iff (state_checked h) (feasible_checked hf)

end SharedStar
