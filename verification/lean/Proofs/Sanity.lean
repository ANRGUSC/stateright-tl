import Proofs.Main
import Proofs.BranchStar
import Proofs.CTLStep
import Proofs.StarStep
import Proofs.SharedStar
import Proofs.Roots
/-!
# The hypotheses of the main theorems can be met

Every graph and class table represents something, and every well-formed formula
table denotes a formula. So the theorems in `Proofs/Main.lean` apply to every
input that the checker accepts, and to every answer it gives.
-/
open Aeneas Aeneas.Std Result Spec

attribute [-simp] List.getElem!_eq_getElem?_getD

namespace kernel.kernel

/-- The transition system that a graph table describes. -/
def systemOf (g : Graph) : TS where
  initial s := ∃ i < g.roots.length, nth g.roots i = s
  deg s := nth g.row (s + 1) - nth g.row s
  target s k := nth g.dst (nth g.row s + k)

theorem represents_graph (g : Graph) : RepresentsGraph g (systemOf g) :=
  ⟨fun _ => Iff.rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem represents_fairness (g : Graph) (fair : alloc.vec.Vec Class) :
    RepresentsFairness g fair (fair.val.map (classOf g)) := by
  unfold RepresentsFairness
  rw [List.forall₂_map_right_iff, List.forall₂_same]
  exact fun c _ => ⟨rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩

theorem denotes_exists (g : Graph) {f : Formula} {edges : ℕ} (ok : FormulaOk f edges) :
    ∃ φ, Denotes g f f.root.val φ := by
  suffices h : ∀ i < f.nodes.length, ∃ φ, Denotes g f i φ from h _ ok.root
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    have hn := ok.nodes i hi
    have he : f.nodes.val[i]? = some f.nodes.val[i]! := by
      rw [getElem!_pos f.nodes.val i hi]; exact List.getElem?_eq_getElem hi
    generalize f.nodes.val[i]! = node at hn he
    have sub : ∀ a < i, ∃ φ, Denotes g f a φ := fun a ha => ih a ha (lt_trans ha hi)
    cases node with
    | Const b => exact ⟨_, .const he⟩
    | Atom a =>
      exact ⟨.atom (fun x => bit (f.atoms.val[a.val]!) (edgeOf g x)), .atom he fun _ _ => Iff.rfl⟩
    | Not a => obtain ⟨φ, h⟩ := sub _ hn; exact ⟨_, .not he h⟩
    | Next a => obtain ⟨φ, h⟩ := sub _ hn; exact ⟨_, .next he h⟩
    | And a b =>
      obtain ⟨φ, h⟩ := sub _ hn.1; obtain ⟨ψ, h'⟩ := sub _ hn.2; exact ⟨_, .and he h h'⟩
    | Or a b =>
      obtain ⟨φ, h⟩ := sub _ hn.1; obtain ⟨ψ, h'⟩ := sub _ hn.2; exact ⟨_, .or he h h'⟩
    | Until a b =>
      obtain ⟨φ, h⟩ := sub _ hn.1; obtain ⟨ψ, h'⟩ := sub _ hn.2; exact ⟨_, .until he h h'⟩
    | Release a b =>
      obtain ⟨φ, h⟩ := sub _ hn.1; obtain ⟨ψ, h'⟩ := sub _ hn.2; exact ⟨_, .release he h h'⟩

/-- The defining equations of `Holds`, for the audit. -/
theorem holds_equations (ρ : ℕ → Step) (b : Bool) (p : Step → Prop) (φ ψ : LTL) (i : ℕ) :
    (Holds ρ (.const b) i ↔ b = true) ∧
    (Holds ρ (.atom p) i ↔ p (ρ i)) ∧
    (Holds ρ (.not φ) i ↔ ¬ Holds ρ φ i) ∧
    (Holds ρ (.and φ ψ) i ↔ Holds ρ φ i ∧ Holds ρ ψ i) ∧
    (Holds ρ (.or φ ψ) i ↔ Holds ρ φ i ∨ Holds ρ ψ i) ∧
    (Holds ρ (.next φ) i ↔ Holds ρ φ (i + 1)) ∧
    (Holds ρ (.until φ ψ) i ↔ ∃ j, i ≤ j ∧ Holds ρ ψ j ∧ ∀ k, i ≤ k → k < j → Holds ρ φ k) ∧
    (Holds ρ (.release φ ψ) i ↔ ∀ j, i ≤ j → Holds ρ ψ j ∨ ∃ k, i ≤ k ∧ k < j ∧ Holds ρ φ k) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- The defining equations of `Leads`, for the audit. -/
theorem leads_equations (G : TS) (s t : ℕ) (x : Step) (rest : List Step) :
    (Leads G s [] t ↔ s = t) ∧
    (Leads G s (x :: rest) t ↔ x.1 = s ∧ x.2 < G.deg s ∧ Leads G (G.target s x.2) rest t) :=
  ⟨Iff.rfl, Iff.rfl⟩

/-- Strong fairness implies weak fairness for the same class. -/
theorem fair_weaken {e : ℕ → Prop} {t : Step → Prop} {ρ : ℕ → Step}
    (h : Fair ⟨true, e, t⟩ ρ) : Fair ⟨false, e, t⟩ ρ := by
  rintro ⟨i, hi⟩
  exact h fun j => ⟨max i j, le_max_right .., hi _ (le_max_left ..)⟩

end kernel.kernel
