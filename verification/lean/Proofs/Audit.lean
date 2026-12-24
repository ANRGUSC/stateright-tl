import Proofs
/-! Prints the specification, and each main theorem with the axioms it depends
on. `../check.sh` compares the output with `audit.expected`, so new axioms or a change to a statement
or to a definition behind it fail the check.

Printing leaves some things out, such as which membership relation `∈` stands for. So the main theorems are also
restated at the end, where nothing declared in `Main.lean` can change what they say. -/
set_option linter.unusedVariables false
open kernel.kernel Spec

#print Step
#print TS
#print Run
#print LTL
#print InfOften
#print Eventually
#print Spec.Fairness
#print Fair
#print ValidLasso
#print unroll
#print steps
#print nth
#print bit
#print states
#print IsStep
#print edgeOf
#print RepresentsGraph
#print RepresentsClass
#print Denotes
#print RepresentsFairness
#print Answers
#print RowsOk
#print GraphOk
#print ClassesOk
#print NodeOk
#print FormulaOk

#check @verified_sound
#print axioms verified_sound
#check @violated_genuine
#print axioms violated_genuine
#check @infeasible_sound
#print axioms infeasible_sound
#check @verified_not_vacuous
#print axioms verified_not_vacuous
#check @check_total
#print axioms check_total
#check @invalid_malformed
#print axioms invalid_malformed
#check @refute_verified_sound
#print axioms refute_verified_sound
#check @refute_violated_genuine
#print axioms refute_violated_genuine
#check @feasible_infeasible_sound
#print axioms feasible_infeasible_sound
#check @feasible_witness_sound
#print axioms feasible_witness_sound
#check @represents_graph
#print axioms represents_graph
#check @represents_fairness
#print axioms represents_fairness
#check @denotes_exists
#print axioms denotes_exists
#check @holds_equations
#print axioms holds_equations
#check @leads_equations
#print axioms leads_equations
#check @components_spec
#print axioms components_spec
#print axioms check

/-! ## Restatement -/

open Aeneas Aeneas.Std

example {P : Type} {inst : Poll P} {g : Graph} {fair : alloc.vec.Vec Class} {f : Formula}
    {lim : Limits} {poll poll' : P} {G : TS} {F : List Spec.Fairness} {φ : LTL} (a : Answers inst)
    (h : check inst g fair f lim poll = Result.ok (Outcome.Verified, poll'))
    (rg : RepresentsGraph g G) (rF : RepresentsFairness g fair F) (rφ : Denotes g f f.root.val φ) :
    ∀ ρ, Run G ρ → (∀ c, List.Mem c F → Fair c ρ) → Holds ρ φ 0 := verified_sound a h rg rF rφ

example {P : Type} {inst : Poll P} {g : Graph} {fair : alloc.vec.Vec Class} {f : Formula}
    {lim : Limits} {poll poll' : P} {G : TS} {F : List Spec.Fairness} {φ : LTL} {t : Trace} (a : Answers inst)
    (h : check inst g fair f lim poll = Result.ok (Outcome.Violated t, poll'))
    (rg : RepresentsGraph g G) (rF : RepresentsFairness g fair F) (rφ : Denotes g f f.root.val φ) :
    ValidLasso G t.start.val (steps t.prefix) (steps t.cycle) ∧
    Run G (unroll (steps t.prefix) (steps t.cycle)) ∧
    (∀ c, List.Mem c F → Fair c (unroll (steps t.prefix) (steps t.cycle))) ∧
    ¬ Holds (unroll (steps t.prefix) (steps t.cycle)) φ 0 := violated_genuine a h rg rF rφ

example {P : Type} {inst : Poll P} {g : Graph} {fair : alloc.vec.Vec Class} {f : Formula}
    {lim : Limits} {poll poll' : P} {G : TS} {F : List Spec.Fairness} {φ : LTL} (a : Answers inst)
    (h : refute inst g fair f lim poll = Result.ok (Outcome.Verified, poll'))
    (rg : RepresentsGraph g G) (rF : RepresentsFairness g fair F) (rφ : Denotes g f f.root.val φ) :
    ∀ ρ, Run G ρ → (∀ c, List.Mem c F → Fair c ρ) → Holds ρ φ 0 := refute_verified_sound a h rg rF rφ

example {P : Type} {inst : Poll P} {g : Graph} {fair : alloc.vec.Vec Class} {f : Formula}
    {lim : Limits} {poll poll' : P} {G : TS} {F : List Spec.Fairness} {φ : LTL} {t : Trace} (a : Answers inst)
    (h : refute inst g fair f lim poll = Result.ok (Outcome.Violated t, poll'))
    (rg : RepresentsGraph g G) (rF : RepresentsFairness g fair F) (rφ : Denotes g f f.root.val φ) :
    ValidLasso G t.start.val (steps t.prefix) (steps t.cycle) ∧
    Run G (unroll (steps t.prefix) (steps t.cycle)) ∧
    (∀ c, List.Mem c F → Fair c (unroll (steps t.prefix) (steps t.cycle))) ∧
    ¬ Holds (unroll (steps t.prefix) (steps t.cycle)) φ 0 := refute_violated_genuine a h rg rF rφ

example {P : Type} {inst : Poll P} {g : Graph} {fair : alloc.vec.Vec Class} {f : Formula}
    {lim : Limits} {poll poll' : P} {G : TS} {F : List Spec.Fairness} {φ : LTL} (a : Answers inst)
    (h : check inst g fair f lim poll = Result.ok (Outcome.Infeasible, poll'))
    (rg : RepresentsGraph g G) (rF : RepresentsFairness g fair F) :
    ∀ ρ, Run G ρ → ¬ ∀ c, List.Mem c F → Fair c ρ := infeasible_sound a h rg rF

example {P : Type} {inst : Poll P} {g : Graph} {fair : alloc.vec.Vec Class} {f : Formula}
    {lim : Limits} {poll poll' : P} {G : TS} {F : List Spec.Fairness} {φ : LTL} (a : Answers inst)
    (h : check inst g fair f lim poll = Result.ok (Outcome.Verified, poll'))
    (rg : RepresentsGraph g G) (rF : RepresentsFairness g fair F) (hF : F ≠ []) :
    ∃ ρ, Run G ρ ∧ ∀ c, List.Mem c F → Fair c ρ := verified_not_vacuous a h rg rF hF

example {P : Type} {inst : Poll P} {g : Graph} {fair : alloc.vec.Vec Class} {f : Formula}
    {lim : Limits} {poll poll' : P} {G : TS} {F : List Spec.Fairness} {φ : LTL} (a : Answers inst)
    (h : feasible inst g fair lim poll = Result.ok (Outcome.Infeasible, poll'))
    (rg : RepresentsGraph g G) (rF : RepresentsFairness g fair F) :
    ∀ ρ, Run G ρ → ¬ ∀ c, List.Mem c F → Fair c ρ := feasible_infeasible_sound a h rg rF

example {P : Type} {inst : Poll P} {g : Graph} {fair : alloc.vec.Vec Class} {f : Formula}
    {lim : Limits} {poll poll' : P} {G : TS} {F : List Spec.Fairness} {φ : LTL} {t : Trace} (a : Answers inst)
    (h : feasible inst g fair lim poll = Result.ok (Outcome.Violated t, poll'))
    (rg : RepresentsGraph g G) (rF : RepresentsFairness g fair F) :
    ValidLasso G t.start.val (steps t.prefix) (steps t.cycle) ∧
    Run G (unroll (steps t.prefix) (steps t.cycle)) ∧
    (∀ c, List.Mem c F → Fair c (unroll (steps t.prefix) (steps t.cycle))) := feasible_witness_sound a h rg rF

example {P : Type} {inst : Poll P} (a : Answers inst) (g : Graph) (fair : alloc.vec.Vec Class) (f : Formula)
    (lim : Limits) (poll : P) : ∃ o poll', check inst g fair f lim poll = Result.ok (o, poll') :=
  check_total a g fair f lim poll

example {P : Type} {inst : Poll P} {g : Graph} {fair : alloc.vec.Vec Class} {f : Formula}
    {lim : Limits} {poll poll' : P} (a : Answers inst)
    (h : check inst g fair f lim poll = Result.ok (Outcome.Invalid, poll')) :
    ¬ (GraphOk g ∧ ClassesOk fair (states g) g.dst.length ∧ FormulaOk f g.dst.length) := invalid_malformed a h
