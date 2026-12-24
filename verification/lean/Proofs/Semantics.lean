import Proofs.Spec
/-! Truth of every entry of the subformula table along a run. -/
open Aeneas Aeneas.Std Result Spec

namespace kernel.kernel

/-- Operands come before operators and atoms exist. -/
def NodeOk (atoms : ℕ) (i : ℕ) : Node → Prop
  | .Const _ => True
  | .Atom a => a.val < atoms
  | .Not a | .Next a => a.val < i
  | .And a b | .Or a b | .Until a b | .Release a b => a.val < i ∧ b.val < i

structure FormulaOk (f : Formula) (edges : ℕ) : Prop where
  root : f.root.val < f.nodes.length
  small : f.nodes.length ≤ 1000000000
  nodes : ∀ i < f.nodes.length, NodeOk f.atoms.length i f.nodes.val[i]!
  atoms : ∀ a < f.atoms.length, (f.atoms.val[a]!).length = edges

/-- `V i t` is the truth of entry `i` at time `t`, given the truth `A` of atoms. -/
def SemAt (A V : ℕ → ℕ → Prop) (i t : ℕ) : Node → Prop
  | .Const b => (V i t ↔ b = true)
  | .Atom a => (V i t ↔ A a.val t)
  | .Not a => (V i t ↔ ¬ V a.val t)
  | .And a b => (V i t ↔ V a.val t ∧ V b.val t)
  | .Or a b => (V i t ↔ V a.val t ∨ V b.val t)
  | .Next a => (V i t ↔ V a.val (t + 1))
  | .Until a b => (V i t ↔ ∃ j, t ≤ j ∧ V b.val j ∧ ∀ k, t ≤ k → k < j → V a.val k)
  | .Release a b => (V i t ↔ ∀ j, t ≤ j → V b.val j ∨ ∃ k, t ≤ k ∧ k < j ∧ V a.val k)

def Sem (nodes : List Node) (A V : ℕ → ℕ → Prop) : Prop :=
  ∀ i < nodes.length, ∀ t, SemAt A V i t nodes[i]!

/-- Truth by recursion on the table. Dangling operands are false. -/
noncomputable def truth (nodes : List Node) (A : ℕ → ℕ → Prop) (i : ℕ) : ℕ → Prop :=
  match nodes[i]! with
  | .Const b => fun _ => b = true
  | .Atom a => A a.val
  | .Not a => fun t => ¬ (if h : a.val < i then truth nodes A a.val t else False)
  | .And a b => fun t => (if h : a.val < i then truth nodes A a.val t else False) ∧
      (if h : b.val < i then truth nodes A b.val t else False)
  | .Or a b => fun t => (if h : a.val < i then truth nodes A a.val t else False) ∨
      (if h : b.val < i then truth nodes A b.val t else False)
  | .Next a => fun t => if h : a.val < i then truth nodes A a.val (t + 1) else False
  | .Until a b => fun t => ∃ j, t ≤ j ∧
      (if h : b.val < i then truth nodes A b.val j else False) ∧
      ∀ k, t ≤ k → k < j → (if h : a.val < i then truth nodes A a.val k else False)
  | .Release a b => fun t => ∀ j, t ≤ j →
      (if h : b.val < i then truth nodes A b.val j else False) ∨
      ∃ k, t ≤ k ∧ k < j ∧ (if h : a.val < i then truth nodes A a.val k else False)
termination_by i

theorem truth_sem {nodes : List Node} {atoms : ℕ} (A : ℕ → ℕ → Prop)
    (ok : ∀ i < nodes.length, NodeOk atoms i nodes[i]!) : Sem nodes A (truth nodes A) := by
  intro i hi t
  have h := ok i hi
  cases hn : nodes[i]! <;> rw [hn] at h <;> simp only [NodeOk] at h <;>
    simp only [SemAt] <;> conv_lhs => rw [truth, hn]
  all_goals simp [h]

/-- Atom truth along a run of the graph. -/
def atomsAlong (g : Graph) (f : Formula) (ρ : ℕ → Step) (a t : ℕ) : Prop :=
  bit (f.atoms.val[a]!) (edgeOf g (ρ t))

/-- Any solution of the semantic equations agrees with the meaning of the formula. -/
theorem denotes_iff {g : Graph} {f : Formula} {ρ : ℕ → Step} {V : ℕ → ℕ → Prop}
    (sem : Sem f.nodes.val (atomsAlong g f ρ) V) (steps : ∀ t, IsStep g (ρ t))
    {i : ℕ} {φ : LTL} (d : Denotes g f i φ) : ∀ t, V i t ↔ Holds ρ φ t := by
  have key : ∀ {i n}, f.nodes.val[i]? = some n → ∀ t, SemAt (atomsAlong g f ρ) V i t n := by
    intro i n h t
    obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp h
    have := sem i hi t
    rwa [getElem!_pos f.nodes.val i hi, he] at this
  induction d with
  | const h => intro t; simpa [SemAt, Holds] using key h t
  | atom h hp =>
    intro t
    have := key h t
    simp only [SemAt, atomsAlong] at this
    rw [this, Holds, hp _ (steps t)]
  | not h _ ih => intro t; have := key h t; simp only [SemAt] at this; rw [this, Holds, ih]
  | and h _ _ iha ihb =>
    intro t; have := key h t; simp only [SemAt] at this; rw [this, Holds, iha, ihb]
  | or h _ _ iha ihb =>
    intro t; have := key h t; simp only [SemAt] at this; rw [this, Holds, iha, ihb]
  | next h _ ih => intro t; have := key h t; simp only [SemAt] at this; rw [this, Holds, ih]
  | «until» h _ _ iha ihb =>
    intro t; have := key h t; simp only [SemAt] at this; rw [this, Holds]; simp only [iha, ihb]
  | release h _ _ iha ihb =>
    intro t; have := key h t; simp only [SemAt] at this; rw [this, Holds]; simp only [iha, ihb]

end kernel.kernel
