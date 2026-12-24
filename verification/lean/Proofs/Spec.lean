import Proofs.Basic
/-!
# What the checker is supposed to decide

Transition systems, infinite runs, LTL and fairness, defined without reference
to the kernel. The last section says when kernel input tables represent them.
Read this file first. The theorems in `Proofs/Main.lean` are only as good as
these definitions.
-/
open Aeneas Aeneas.Std Result

namespace Spec

/-- A step is a source state and the position of an edge among those leaving it.
Parallel edges are different steps. -/
abbrev Step := ℕ × ℕ

/-- A transition system. State `s` has `deg s` outgoing edges. -/
structure TS where
  initial : ℕ → Prop
  deg : ℕ → ℕ
  target : ℕ → ℕ → ℕ

/-- An infinite run starts in an initial state and follows existing edges. -/
def Run (G : TS) (ρ : ℕ → Step) : Prop :=
  G.initial (ρ 0).1 ∧
  ∀ i, (ρ i).2 < G.deg (ρ i).1 ∧ (ρ (i + 1)).1 = G.target (ρ i).1 (ρ i).2

/-- Atoms are properties of a step. State atoms ignore the edge. -/
inductive LTL where
  | const (b : Bool)
  | atom (p : Step → Prop)
  | not (φ : LTL)
  | and (φ ψ : LTL)
  | or (φ ψ : LTL)
  | next (φ : LTL)
  | until (φ ψ : LTL)
  | release (φ ψ : LTL)

/-- `Holds ρ φ i`: the suffix of `ρ` from position `i` satisfies `φ`. -/
def Holds (ρ : ℕ → Step) : LTL → ℕ → Prop
  | .const b, _ => b = true
  | .atom p, i => p (ρ i)
  | .not φ, i => ¬ Holds ρ φ i
  | .and φ ψ, i => Holds ρ φ i ∧ Holds ρ ψ i
  | .or φ ψ, i => Holds ρ φ i ∨ Holds ρ ψ i
  | .next φ, i => Holds ρ φ (i + 1)
  | .until φ ψ, i => ∃ j, i ≤ j ∧ Holds ρ ψ j ∧ ∀ k, i ≤ k → k < j → Holds ρ φ k
  | .release φ ψ, i => ∀ j, i ≤ j → Holds ρ ψ j ∨ ∃ k, i ≤ k ∧ k < j ∧ Holds ρ φ k

/-- Infinitely often. -/
def InfOften (P : ℕ → Prop) : Prop := ∀ i, ∃ j, i ≤ j ∧ P j
/-- From some point on. -/
def Eventually (P : ℕ → Prop) : Prop := ∃ i, ∀ j, i ≤ j → P j

/-- An action class. Being enabled is a property of the state and need not
coincide with having an edge in the class. -/
structure Fairness where
  strong : Bool
  enabled : ℕ → Prop
  taken : Step → Prop

/-- Weak fairness: if enabled from some point on, then taken infinitely often.
Strong fairness: if enabled infinitely often, then taken infinitely often. -/
def Fair (c : Fairness) (ρ : ℕ → Step) : Prop :=
  match c.strong with
  | false => Eventually (fun i => c.enabled (ρ i).1) → InfOften (fun i => c.taken (ρ i))
  | true => InfOften (fun i => c.enabled (ρ i).1) → InfOften (fun i => c.taken (ρ i))

/-- `steps` leads from `s` to `t` along existing edges. -/
def Leads (G : TS) : ℕ → List Step → ℕ → Prop
  | s, [], t => s = t
  | s, (s', k) :: rest, t => s' = s ∧ k < G.deg s ∧ Leads G (G.target s k) rest t

/-- A prefix from an initial state followed by a nonempty closed cycle. -/
structure ValidLasso (G : TS) (start : ℕ) (pre cycle : List Step) : Prop where
  initial : G.initial start
  nonempty : cycle ≠ []
  joins : ∃ entry, Leads G start pre entry ∧ Leads G entry cycle entry

/-- The infinite run that takes the prefix once and the cycle forever. -/
def unroll (pre cycle : List Step) (i : ℕ) : Step :=
  if i < pre.length then pre[i]! else cycle[(i - pre.length) % cycle.length]!

/-! ## Representation of kernel input -/

open kernel.kernel

/-- Entry of a vector of machine integers, as a natural number. -/
abbrev nth (v : alloc.vec.Vec Usize) (i : ℕ) : ℕ := (v.val[i]!).val
/-- Entry of a truth table. -/
abbrev bit (v : alloc.vec.Vec Bool) (i : ℕ) : Prop := v.val[i]! = true

/-- Number of states of a kernel graph. -/
abbrev states (g : Graph) : ℕ := g.row.length - 1
/-- A step of the graph, that is, an existing edge. -/
def IsStep (g : Graph) (x : Step) : Prop :=
  x.1 < states g ∧ x.2 < nth g.row (x.1 + 1) - nth g.row x.1
/-- The number of the edge behind a step. -/
abbrev edgeOf (g : Graph) (x : Step) : ℕ := nth g.row x.1 + x.2

structure RepresentsGraph (g : Graph) (G : TS) : Prop where
  initial : ∀ s, G.initial s ↔ ∃ i < g.roots.length, nth g.roots i = s
  deg : ∀ s < states g, G.deg s = nth g.row (s + 1) - nth g.row s
  target : ∀ x, IsStep g x → G.target x.1 x.2 = nth g.dst (edgeOf g x)

structure RepresentsClass (g : Graph) (c : Class) (F : Fairness) : Prop where
  strong : F.strong = c.strong
  enabled : ∀ s < states g, F.enabled s ↔ bit c.enabled s
  taken : ∀ x, IsStep g x → (F.taken x ↔ bit c.taken (edgeOf g x))

/-- Entry `i` of the subformula table stands for `φ`. -/
inductive Denotes (g : Graph) (f : Formula) : ℕ → LTL → Prop where
  | const {i b} : f.nodes.val[i]? = some (.Const b) → Denotes g f i (.const b)
  | atom {i a p} : f.nodes.val[i]? = some (.Atom a) →
      (∀ x, IsStep g x → (p x ↔ bit (f.atoms.val[a.val]!) (edgeOf g x))) →
      Denotes g f i (.atom p)
  | not {i a φ} : f.nodes.val[i]? = some (.Not a) → Denotes g f a.val φ →
      Denotes g f i (.not φ)
  | and {i a b φ ψ} : f.nodes.val[i]? = some (.And a b) → Denotes g f a.val φ →
      Denotes g f b.val ψ → Denotes g f i (.and φ ψ)
  | or {i a b φ ψ} : f.nodes.val[i]? = some (.Or a b) → Denotes g f a.val φ →
      Denotes g f b.val ψ → Denotes g f i (.or φ ψ)
  | next {i a φ} : f.nodes.val[i]? = some (.Next a) → Denotes g f a.val φ →
      Denotes g f i (.next φ)
  | until {i a b φ ψ} : f.nodes.val[i]? = some (.Until a b) → Denotes g f a.val φ →
      Denotes g f b.val ψ → Denotes g f i (.until φ ψ)
  | release {i a b φ ψ} : f.nodes.val[i]? = some (.Release a b) → Denotes g f a.val φ →
      Denotes g f b.val ψ → Denotes g f i (.release φ ψ)

/-- Fairness tables stand for a list of classes, in order. -/
def RepresentsFairness (g : Graph) (fair : alloc.vec.Vec Class) (F : List Fairness) : Prop :=
  List.Forall₂ (RepresentsClass g) fair.val F

/-- The caller's stop signal always answers. It may answer anything. -/
def Answers {P : Type _} (inst : Poll P) : Prop := ∀ p, ∃ r, inst.poll p = ok r

/-! ## Derived operators

The Rust constructors in `src/temporal/ltl.rs` build these from the kernel's
operators. They mean what they should. -/

section
variable (ρ : ℕ → Step) (φ ψ : LTL) (i : ℕ)

theorem holds_eventually :
    Holds ρ (.until (.const true) φ) i ↔ ∃ j, i ≤ j ∧ Holds ρ φ j := by
  simp [Holds]

theorem holds_always :
    Holds ρ (.release (.const false) φ) i ↔ ∀ j, i ≤ j → Holds ρ φ j := by
  simp [Holds]

theorem holds_implies : Holds ρ (.or (.not φ) ψ) i ↔ (Holds ρ φ i → Holds ρ ψ i) := by
  simp only [Holds]; tauto

theorem holds_leads_to :
    Holds ρ (.release (.const false) (.or (.not φ) (.until (.const true) ψ))) i ↔
      ∀ j, i ≤ j → Holds ρ φ j → ∃ k, j ≤ k ∧ Holds ρ ψ k := by
  rw [holds_always]; simp only [holds_implies, holds_eventually]

theorem holds_weak_until :
    Holds ρ (.release ψ (.or φ ψ)) i ↔
      (∀ j, i ≤ j → Holds ρ φ j) ∨
      ∃ j, i ≤ j ∧ Holds ρ ψ j ∧ ∀ k, i ≤ k → k < j → Holds ρ φ k := by
  simp only [Holds]
  constructor
  · intro h
    by_cases hψ : ∃ j, i ≤ j ∧ Holds ρ ψ j
    · right
      classical
      obtain ⟨h1, h2⟩ := Nat.find_spec hψ
      refine ⟨Nat.find hψ, h1, h2, fun k hk hlt => ?_⟩
      have no : ∀ l, i ≤ l → l ≤ k → ¬ Holds ρ ψ l := fun l hl hlk hh =>
        Nat.find_min hψ (lt_of_le_of_lt hlk hlt) ⟨hl, hh⟩
      rcases h k hk with (h' | h') | ⟨l, hl, hlt', h'⟩
      · exact h'
      · exact absurd h' (no k hk le_rfl)
      · exact absurd h' (no l hl hlt'.le)
    · left
      intro j hj
      rcases h j hj with (h' | h') | ⟨l, hl, _, h'⟩
      · exact h'
      · exact absurd ⟨j, hj, h'⟩ hψ
      · exact absurd ⟨l, hl, h'⟩ hψ
  · rintro (h | ⟨j, hj, hψ, h⟩) l hl
    · exact Or.inl (Or.inl (h l hl))
    · rcases lt_trichotomy l j with hlt | rfl | hgt
      · exact Or.inl (Or.inl (h l hl hlt))
      · exact Or.inl (Or.inr hψ)
      · exact Or.inr ⟨j, hj, hgt, hψ⟩
end

end Spec
