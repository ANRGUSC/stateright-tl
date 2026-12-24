import Proofs.Replay
/-! From positions of a finite word to the infinite run that a trace stands for. -/
open Aeneas Aeneas.Std Result Spec

namespace kernel.kernel

/-- An infinite run of the kernel graph. -/
def RunOf (g : Graph) (ρ : ℕ → Step) : Prop :=
  (∃ i < g.roots.length, nth g.roots i = (ρ 0).1) ∧
  ∀ t, IsStep g (ρ t) ∧ (ρ (t + 1)).1 = nth g.dst (edgeOf g (ρ t))

/-- A class read from its tables. -/
def classOf (g : Graph) (c : Class) : Fairness :=
  ⟨c.strong, fun s => bit c.enabled s, fun x => bit c.taken (edgeOf g x)⟩

/-- Every class is respected. -/
def FairRun (g : Graph) (fair : alloc.vec.Vec Class) (ρ : ℕ → Step) : Prop :=
  ∀ j < fair.length, Fair (classOf g fair.val[j]!) ρ

/-- Truth of the root formula at the start of a run. -/
def Satisfies (g : Graph) (f : Formula) (ρ : ℕ → Step) : Prop :=
  truth f.nodes.val (atomsAlong g f ρ) f.root.val 0

/-- The infinite run of a trace. -/
def runOf (t : Trace) : ℕ → Step := unroll (steps t.prefix) (steps t.cycle)

theorem unroll_pos {p c : List Step} (hc : 0 < c.length) (t : ℕ) :
    unroll p c t = (p ++ c)[pos (p ++ c).length p.length t]! := by
  unfold unroll pos
  split
  · rw [getElem!_append_left' _ _ _ (by assumption)]
  · rw [List.length_append, Nat.add_sub_cancel_left]
    have := Nat.mod_lt (t - p.length) hc
    simp only [List.getElem!_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
where
  getElem!_append_left' (p c : List Step) (t : ℕ) (h : t < p.length) : p[t]! = (p ++ c)[t]! := by
    simp only [List.getElem!_eq_getElem?_getD]
    rw [List.getElem?_append_left h]

section
variable {g : Graph} {t : Trace}

theorem steps_length (v : alloc.vec.Vec (Usize × Usize)) : (steps v).length = v.length := by
  simp [steps]

theorem IsLasso.run (h : IsLasso g t) : RunOf g (runOf t) := by
  obtain ⟨h1, h2, e, p, q⟩ := h
  have hc : 0 < (steps t.cycle).length := by rw [steps_length]; exact h2
  have hne : steps t.prefix ++ steps t.cycle ≠ [] := by
    intro h; have := congrArg List.length h
    rw [List.length_append, List.length_nil] at this; omega
  obtain ⟨f1, f2, f3, f4⟩ := (p.append q).facts hne
  have hcyc := (q.facts (by intro h; rw [h] at hc; simp at hc)).1
  have hlo : (steps t.prefix).length < (steps t.prefix ++ steps t.cycle).length := by
    rw [List.length_append]; omega
  refine ⟨?_, fun i => ?_⟩
  · rw [runOf, unroll_pos hc, pos_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hlo), f1]; exact h1
  · rw [runOf, unroll_pos hc, unroll_pos hc, pos_succ hlo]
    refine ⟨f2 _ (pos_lt hlo), ?_⟩
    unfold after
    split
    · exact f3 _ (by assumption)
    · have hl := pos_lt (t := i) hlo
      rw [show pos (steps t.prefix ++ steps t.cycle).length (steps t.prefix).length i
        = (steps t.prefix ++ steps t.cycle).length - 1 by omega, f4, ← hcyc]
      simp only [List.getElem!_eq_getElem?_getD]
      rw [List.getElem?_append_right le_rfl, Nat.sub_self]

theorem cycle_getElem {j : ℕ} (hj : j < t.cycle.length) :
    ((steps t.prefix ++ steps t.cycle)[(steps t.prefix).length + j]!).1 = (t.cycle.val[j]!).1.val := by
  simp only [List.getElem!_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  have : j < t.cycle.val.length := hj
  simp [steps, List.getElem?_eq_getElem this]

/-- The finite test of a class agrees with fairness of the infinite run. -/
theorem fairCycle_iff (h : IsLasso g t) {word : alloc.vec.Vec Usize}
    (hw : word.val.map UScalar.val = (steps t.prefix ++ steps t.cycle).map (edgeOf g)) (c : Class) :
    FairCycle c word t.prefix.length t.cycle ↔ Fair (classOf g c) (runOf t) := by
  have hc : 0 < (steps t.cycle).length := by rw [steps_length]; exact h.nonempty
  set w := steps t.prefix ++ steps t.cycle with hwd
  have hwl : word.length = w.length := by simpa using congrArg List.length hw
  have hlo : (steps t.prefix).length < w.length := by rw [hwd, List.length_append]; omega
  have hp : t.prefix.length = (steps t.prefix).length := (steps_length _).symm
  have hget : ∀ x < w.length, nth word x = edgeOf g w[x]! := by
    intro x hx
    have := congrArg (fun l => l[x]?) hw
    simp only [List.getElem?_map] at this
    rw [List.getElem?_eq_getElem hx, List.getElem?_eq_getElem (by rw [← hwl] at hx; exact hx)] at this
    simp only [Option.map_some, Option.some.injEq] at this
    rw [nth, getElem!_pos w x hx, getElem!_pos word.val x (by rw [← hwl] at hx; exact hx)]
    exact this
  have htaken : InfOften (fun i => bit c.taken (edgeOf g (runOf t i))) ↔
      ∃ j, t.prefix.length ≤ j ∧ j < word.length ∧ bit c.taken (nth word j) := by
    have := infOften_pos hlo (fun x => bit c.taken (edgeOf g w[x]!))
    simp only [runOf, unroll_pos hc]
    rw [this, hp, hwl]
    exact ⟨fun ⟨x, a, b, d⟩ => ⟨x, a, b, by rw [hget x b]; exact d⟩,
      fun ⟨x, a, b, d⟩ => ⟨x, a, b, by rw [hget x b] at d; exact d⟩⟩
  have hcl : w.length = (steps t.prefix).length + t.cycle.length := by
    rw [hwd, List.length_append, steps_length t.cycle]
  have henabled : InfOften (fun i => bit c.enabled (runOf t i).1) ↔
      ∃ j < t.cycle.length, bit c.enabled (t.cycle.val[j]!).1.val := by
    have := infOften_pos hlo (fun x => bit c.enabled (w[x]!).1)
    simp only [runOf, unroll_pos hc]
    rw [this]
    constructor
    · rintro ⟨x, a, b, d⟩
      refine ⟨x - (steps t.prefix).length, by omega, ?_⟩
      rw [← cycle_getElem (by omega), show (steps t.prefix).length + (x - (steps t.prefix).length) = x by omega]
      exact d
    · rintro ⟨j, a, d⟩
      exact ⟨(steps t.prefix).length + j, by omega, by omega, by rw [hwd, cycle_getElem a]; exact d⟩
  have halways : Eventually (fun i => bit c.enabled (runOf t i).1) ↔
      ∀ j < t.cycle.length, bit c.enabled (t.cycle.val[j]!).1.val := by
    have := eventually_pos hlo (fun x => bit c.enabled (w[x]!).1)
    simp only [runOf, unroll_pos hc]
    rw [this]
    constructor
    · intro hh j hj
      have := hh ((steps t.prefix).length + j) (by omega) (by omega)
      rwa [hwd, cycle_getElem hj] at this
    · intro hh x hx hx'
      have := hh (x - (steps t.prefix).length) (by omega)
      rwa [← cycle_getElem (by omega), show (steps t.prefix).length + (x - (steps t.prefix).length) = x by omega] at this
  unfold FairCycle Fair classOf
  cases c.strong <;> simp only [Bool.false_eq_true, ite_true, ite_false]
  · rw [htaken, halways]
    constructor
    · rintro (h | ⟨j, h1, h2⟩) h3
      · exact h
      · exact absurd (h3 j h1) h2
    · intro h
      by_cases h3 : ∀ j < t.cycle.length, bit c.enabled (t.cycle.val[j]!).1.val
      · exact Or.inl (h h3)
      · push Not at h3; exact Or.inr h3
  · rw [htaken, henabled]
    constructor
    · rintro (h | h) h'
      · exact h
      · exact absurd h' h
    · intro h
      by_cases h' : ∃ j < t.cycle.length, bit c.enabled (t.cycle.val[j]!).1.val
      · exact Or.inl (h h')
      · exact Or.inr h'

end

/-- Replay decides whether a trace is a fair run that violates the formula. -/
@[step]
theorem refutes_spec (g : Graph) (fair : alloc.vec.Vec Class) (f : Formula) (t : Trace)
    (ok : GraphOk g) (hc : ClassesOk fair (states g) g.dst.length) (hf : FormulaOk f g.dst.length) :
    refutes g fair f t ⦃ b =>
      (b = true → IsLasso g t ∧ FairRun g fair (runOf t) ∧ ¬ Satisfies g f (runOf t)) ∧
      (b = false → t.prefix.length + t.cycle.length ≤ 4000000000 →
        IsLasso g t → FairRun g fair (runOf t) → Satisfies g f (runOf t)) ⦄ := by
  unfold refutes
  step as ⟨o, h1, h2⟩
  split
  · simp only [WP.spec_ok, Bool.false_eq_true, false_implies, true_and, forall_const]
    intro hl h
    rcases h2 rfl with h3 | h3
    · exact absurd h h3
    · omega
  · rename_i word
    obtain ⟨hl, hw⟩ := h1 word rfl
    have hrun := hl.run
    have hwl : word.length = (steps t.prefix ++ steps t.cycle).length := by
      simpa using congrArg List.length hw
    have hcyc : 0 < (steps t.cycle).length := by rw [steps_length]; exact hl.nonempty
    have hlo : t.prefix.length < word.length := by
      rw [hwl, List.length_append, steps_length, steps_length]; have := hl.nonempty; omega
    have hget : ∀ x < word.length, nth word x = edgeOf g (steps t.prefix ++ steps t.cycle)[x]! := by
      intro x hx
      have := congrArg (fun l => l[x]?) hw
      simp only [List.getElem?_map] at this
      rw [List.getElem?_eq_getElem hx, List.getElem?_eq_getElem (by rw [hwl] at hx; exact hx)] at this
      simp only [Option.map_some, Option.some.injEq] at this
      rw [nth, getElem!_pos (steps t.prefix ++ steps t.cycle) x (by rw [hwl] at hx; exact hx), getElem!_pos word.val x hx]
      exact this
    have hrunAt : ∀ i, edgeOf g (runOf t i) = nth word (pos word.length t.prefix.length i) := by
      intro i
      rw [runOf, unroll_pos hcyc, hget _ (pos_lt hlo), hwl, steps_length]
    have hstep : ∀ x < word.length, IsStep g (steps t.prefix ++ steps t.cycle)[x]! := by
      intro x hx
      obtain ⟨_, _, e, p, q⟩ := hl
      exact ((p.append q).facts (by intro h; rw [h, List.length_nil] at hwl; omega)).2.1 x (by omega)
    have hedge : ∀ j < word.length, nth word j < g.dst.length := by
      intro j hj; rw [hget j hj]; exact ok.edge_lt (hstep j hj)
    have hstate : ∀ j < t.cycle.length, (t.cycle.val[j]!).1.val < states g := by
      intro j hj
      rw [← cycle_getElem hj]
      exact (hstep _ (by rw [hwl, List.length_append, steps_length t.cycle]; omega)).1
    step as ⟨b, hb⟩
    have hfair : b = true ↔ FairRun g fair (runOf t) := by
      rw [hb]
      constructor
      · intro h j hj; exact (fairCycle_iff hl hw _).mp (h j (by simp) hj)
      · intro h j _ hj; exact (fairCycle_iff hl hw _).mpr (h j hj)
    split
    · have hsem := truth_sem (nodes := f.nodes.val) (atomsAlong g f (runOf t)) hf.nodes
      step with holds_spec f word t.prefix.len g.dst.length _ hf hlo hedge (by
        have : (fun a i => bit (f.atoms.val[a]!) (nth word (pos word.length t.prefix.len.val i))) =
            atomsAlong g f (runOf t) := by
          funext a i; rw [atomsAlong, hrunAt]; rfl
        rw [this]; exact hsem) as ⟨r, hr⟩
      have hr' : r = true ↔ Satisfies g f (runOf t) := hr
      cases r <;> simp_all
    · simp only [WP.spec_ok, Bool.false_eq_true, false_implies, true_and, forall_const]
      intro _ _ h
      exact absurd (hfair.mpr h) (by assumption)

end kernel.kernel
