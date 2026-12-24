import Proofs.BranchStar

/-! Verdict selection over the Rust initial-state vector. The invariant
records both absence of a feasible failure and exactly when the prefix
contains an infeasible root. -/

open Aeneas Aeneas.Std Result Spec
attribute [-simp] List.getElem!_eq_getElem?_getD

namespace kernel.roots

variable (r : alloc.vec.Vec Usize) (l f : alloc.vec.Vec Bool)

def Safe (j : ℕ) : Prop :=
  ∀ i < j, f.val[nth r i]! = true → l.val[nth r i]! = true

def Gap (j : ℕ) : Prop :=
  ∃ i < j, f.val[nth r i]! ≠ true

def Correct : Answer → Prop
  | .Pass => ∀ i < r.length, f.val[nth r i]! = true ∧ l.val[nth r i]! = true
  | .Fail s => ∃ i < r.length, nth r i = s.val ∧ Safe r l f i ∧
      f.val[s.val]! = true ∧ l.val[s.val]! ≠ true
  | .Missing => Gap r f r.length ∧ Safe r l f r.length

theorem safe_succ {j : ℕ} (h : Safe r l f j)
    (ok : f.val[nth r j]! = true → l.val[nth r j]! = true) :
    Safe r l f (j + 1) := by
  intro i hi
  rcases Nat.lt_or_ge i j with lt | ge
  · exact h i lt
  · have : i = j := by omega
    subst i
    exact ok

theorem gap_succ {j : ℕ} (ok : f.val[nth r j]! = true) :
    Gap r f (j + 1) ↔ Gap r f j := by
  constructor <;> rintro ⟨i, hi, bad⟩
  · have : i ≠ j := by intro e; subst i; exact bad ok
    exact ⟨i, by omega, bad⟩
  · exact ⟨i, by omega, bad⟩

def Bounded : Prop :=
  ∀ i < r.length, nth r i < l.length ∧ nth r i < f.length

theorem pass_correct (safe : Safe r l f r.length) (no : ¬ Gap r f r.length) :
    Correct r l f .Pass := by
  intro i hi
  have ok : f.val[nth r i]! = true := by
    apply Classical.byContradiction
    intro bad
    exact no ⟨i, hi, bad⟩
  exact ⟨ok, safe i hi ok⟩

theorem decide_loop_spec (missing : Bool) (j : Usize) (bound : Bounded r l f)
    (le : j.val ≤ r.length) (safe : Safe r l f j.val)
    (gap : missing = true ↔ Gap r f j.val) :
    decide_loop r l f missing j ⦃ ans => Correct r l f ans ⦄ := by
  unfold decide_loop
  simp only []
  split
  · have hj : j.val < r.length := by scalar_tac
    step as ⟨s, hs⟩
    have eq : nth r j.val = s.val := by rw [hs, nth]
    obtain ⟨hl, hf⟩ := bound j.val hj
    rw [eq] at hl hf
    step as ⟨b, hb⟩
    split
    · have yes : f.val[nth r j.val]! = true := by rw [eq, ← hb]; assumption
      step as ⟨v, hv⟩
      split
      · have good : l.val[nth r j.val]! = true := by rw [eq, ← hv]; assumption
        step as ⟨k, hk⟩
        have next : k.val = j.val + 1 := by scalar_tac
        refine decide_loop_spec r l f missing k bound (by omega) ?_ ?_
        · rw [next]
          exact safe_succ r l f safe (fun _ => good)
        · rw [next, gap_succ r f yes]
          exact gap
      · simp only [WP.spec_ok]
        rw [eq] at yes
        exact ⟨j.val, hj, eq, safe, yes, by rw [← hv]; assumption⟩
    · have no : f.val[nth r j.val]! ≠ true := by rw [eq, ← hb]; assumption
      step as ⟨k, hk⟩
      have next : k.val = j.val + 1 := by scalar_tac
      refine decide_loop_spec r l f true k bound (by omega) ?_ ?_
      · rw [next]
        exact safe_succ r l f safe (fun h => False.elim (no h))
      · exact ⟨fun _ => ⟨j.val, by omega, no⟩, fun _ => rfl⟩
  · have done : j.val = r.length := by scalar_tac
    rw [done] at safe gap
    split
    · simp only [WP.spec_ok]
      exact ⟨gap.mp (by assumption), safe⟩
    · simp only [WP.spec_ok]
      exact pass_correct r l f safe (mt gap.mpr (by assumption))
termination_by r.length - j.val
decreasing_by all_goals scalar_decr_tac

theorem decide_spec (bound : Bounded r l f) :
    kernel.roots.decide r l f ⦃ ans => Correct r l f ans ⦄ := by
  apply decide_loop_spec r l f false 0#usize bound
  · exact Nat.zero_le _
  · intro i hi
    exact False.elim (Nat.not_lt_zero i hi)
  · simp [Gap]

open BranchStar
variable {G : TS} {D : Domain G} {F : List Fairness} {o : Oracle} {a : BranchStar.State}

def Sound (G : TS) (F : List Fairness) (a : BranchStar.State) : Answer → Prop
  | .Pass => ∀ s, G.initial s → (∃ ρ, FairFrom G F s ρ) ∧ satisfies G F a s
  | .Fail s => G.initial s.val ∧ (∃ ρ, FairFrom G F s.val ρ) ∧ ¬ satisfies G F a s.val
  | .Missing => (∃ s, G.initial s ∧ ¬ ∃ ρ, FairFrom G F s ρ) ∧
      ¬ ∃ s, G.initial s ∧ (∃ ρ, FairFrom G F s ρ) ∧ ¬ satisfies G F a s

theorem correct_sound (h : Checked D F o a) (hf : Feasibility D F o)
    (roots : ∀ s, G.initial s ↔ ∃ i < r.length, nth r i = s)
    (labels : ∀ s, G.initial s → l.val[s]! = label o a s)
    (feasible : ∀ s, G.initial s → f.val[s]! = o (.const true) s)
    (ans : Answer) (ok : Correct r l f ans) : Sound G F a ans := by
  cases ans with
  | Pass =>
    apply (initial_results h hf).1.mp
    intro s hs
    obtain ⟨i, hi, rfl⟩ := (roots s).mp hs
    rw [← feasible _ hs, ← labels _ hs]
    exact ok i hi
  | Fail s =>
    obtain ⟨i, hi, eq, _, yes, bad⟩ := ok
    have hs := (roots s.val).mpr ⟨i, hi, eq⟩
    rw [feasible _ hs] at yes
    rw [labels _ hs] at bad
    exact ⟨hs, (feasible_iff hf _ hs).mp yes,
      fun sat => bad ((label_correct h _ (D.roots _ hs)).mpr sat)⟩
  | Missing =>
    apply (no_fair_behavior_iff h hf).mp
    obtain ⟨⟨i, hi, bad⟩, safe⟩ := ok
    have hs := (roots _).mpr ⟨i, hi, rfl⟩
    rw [feasible _ hs] at bad
    refine ⟨⟨_, hs, bad⟩, ?_⟩
    rintro ⟨s, hs', yes, no⟩
    obtain ⟨j, hj, rfl⟩ := (roots s).mp hs'
    rw [← feasible _ hs'] at yes
    rw [← labels _ hs'] at no
    exact no (safe j hj yes)

theorem decide_sound (bound : Bounded r l f)
    (h : Checked D F o a) (hf : Feasibility D F o)
    (roots : ∀ s, G.initial s ↔ ∃ i < r.length, nth r i = s)
    (labels : ∀ s, G.initial s → l.val[s]! = label o a s)
    (feasible : ∀ s, G.initial s → f.val[s]! = o (.const true) s) :
    kernel.roots.decide r l f ⦃ ans => Sound G F a ans ⦄ := by
  refine WP.spec_mono (decide_spec r l f bound) ?_
  exact correct_sound r l f h hf roots labels feasible

end kernel.roots
