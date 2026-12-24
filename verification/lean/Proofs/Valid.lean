import Proofs.Semantics
/-! Validation accepts exactly the well-formed inputs. -/
open Aeneas Aeneas.Std Result Spec

namespace kernel.kernel

@[simp, scalar_tac_simps, grind =] theorem CAP_val : CAP.val = 4000000000 := by
  simp [CAP]
@[simp, scalar_tac_simps, grind =] theorem TABLE_val : TABLE.val = 1000000000 := by
  simp [TABLE]
@[simp, scalar_tac_simps, grind =] theorem BUCKETS_val : BUCKETS.val = 65536 := by
  simp [BUCKETS]

/-- Compressed rows: `row` is ascending from 0 to the number of edges and every
edge leads to one of `n` nodes. -/
structure RowsOk (row dst : alloc.vec.Vec Usize) (n : ℕ) : Prop where
  length : row.length = n + 1
  zero : nth row 0 = 0
  last : nth row n = dst.length
  mono : ∀ i < n, nth row i ≤ nth row (i + 1)
  target : ∀ k < dst.length, nth dst k < n

structure GraphOk (g : Graph) : Prop where
  rows : RowsOk g.row g.dst (states g)
  small : g.row.length ≤ 4000000000
  edges : g.dst.length ≤ 4000000000
  nonempty : 0 < g.roots.length
  roots : ∀ i < g.roots.length, nth g.roots i < states g

def ClassesOk (fair : alloc.vec.Vec Class) (states edges : ℕ) : Prop :=
  fair.length ≤ 1000000000 ∧ ∀ j < fair.length,
    (fair.val[j]!).enabled.length = states ∧ (fair.val[j]!).taken.length = edges

@[step]
theorem all_below_loop_spec (v : alloc.vec.Vec Usize) (n i : Usize) :
    all_below_loop v n i ⦃ b => b = true ↔ ∀ j, i.val ≤ j → j < v.length → nth v j < n.val ⦄ := by
  unfold all_below_loop
  simp only []
  split
  · step as ⟨x, hx⟩
    split
    · simp; grind
    · step
      step
      grind
  · simp; grind
termination_by v.length - i.val
decreasing_by scalar_decr_tac

@[step]
theorem ascending_loop_spec (row : alloc.vec.Vec Usize) (i : Usize) (hi : 1 ≤ i.val) :
    ascending_loop row i ⦃ b => b = true ↔
      ∀ j, i.val ≤ j → j < row.length → nth row (j - 1) ≤ nth row j ⦄ := by
  unfold ascending_loop
  simp only []
  split
  · step as ⟨i2, hi2⟩
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    split
    · simp; grind
    · step
      step
      grind
  · simp; grind
termination_by row.length - i.val
decreasing_by scalar_decr_tac

@[step]
theorem valid_graph_spec (g : Graph) : valid_graph g ⦃ b => b = true ↔ GraphOk g ⦄ := by
  have key : GraphOk g ↔ (0 < g.row.length ∧ g.row.length ≤ 4000000000 ∧
      g.dst.length ≤ 4000000000 ∧ 0 < g.roots.length ∧ nth g.row 0 = 0 ∧
      nth g.row (g.row.length - 1) = g.dst.length ∧
      (∀ j, 1 ≤ j → j < g.row.length → nth g.row (j - 1) ≤ nth g.row j) ∧
      (∀ j, 0 ≤ j → j < g.dst.length → nth g.dst j < g.row.length - 1) ∧
      (∀ j, 0 ≤ j → j < g.roots.length → nth g.roots j < g.row.length - 1)) := by
    constructor
    · rintro ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7, h8, h9⟩
      refine ⟨by omega, h6, h7, h8, h2, h3, fun j h hj => ?_, fun j _ => h5 j, fun j _ => h9 j⟩
      have := h4 (j - 1) (by omega)
      rwa [show j - 1 + 1 = j by omega] at this
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      refine ⟨⟨?_, h5, h6, ?_, fun k => h8 k (Nat.zero_le _)⟩, h2, h3, h4,
        fun i => h9 i (Nat.zero_le _)⟩
      · simp only [states]; omega
      · intro i h
        have := h7 (i + 1) (by omega) (by simp only [states] at h; omega)
        rwa [Nat.add_sub_cancel] at this
  rw [key]
  unfold valid_graph
  simp only []
  split
  · simp; scalar_tac
  split
  · simp; scalar_tac
  split
  · simp; scalar_tac
  split
  · simp; scalar_tac
  step as ⟨n, hn⟩
  step as ⟨x, hx⟩
  split
  · simp; grind
  step as ⟨y, hy⟩
  split
  · simp; grind
  step as ⟨b, hb⟩
  split
  · step as ⟨b1, hb1⟩
    split
    · step as ⟨b2, hb2⟩
      grind
    · simp; grind
  · simp; grind

@[step]
theorem valid_classes_loop_spec (fair : alloc.vec.Vec Class) (states edges j : Usize) :
    valid_classes_loop fair states edges j ⦃ b => b = true ↔ ∀ k, j.val ≤ k → k < fair.length →
      (fair.val[k]!).enabled.length = states.val ∧ (fair.val[k]!).taken.length = edges.val ⦄ := by
  unfold valid_classes_loop
  simp only []
  split
  · step as ⟨c, hc⟩
    split
    · simp; grind
    split
    · simp; grind
    step
    step
    grind
  · simp; grind
termination_by fair.length - j.val
decreasing_by scalar_decr_tac

@[step]
theorem valid_classes_spec (fair : alloc.vec.Vec Class) (states edges : Usize) :
    valid_classes fair states edges ⦃ b => b = true ↔ ClassesOk fair states.val edges.val ⦄ := by
  unfold valid_classes ClassesOk
  simp only []
  split
  · simp; scalar_tac
  · step
    grind

@[step]
theorem valid_node_spec (node : Node) (i atoms : Usize) :
    valid_node node i atoms ⦃ b => b = true ↔ NodeOk atoms.val i.val node ⦄ := by
  unfold valid_node
  cases node <;> simp only [NodeOk] <;> (try split) <;> simp <;> scalar_tac

@[step]
theorem valid_nodes_loop_spec (nodes : alloc.vec.Vec Node) (atoms i : Usize) :
    valid_nodes_loop nodes atoms i ⦃ b => b = true ↔ ∀ k, i.val ≤ k → k < nodes.length →
      NodeOk atoms.val k nodes.val[k]! ⦄ := by
  unfold valid_nodes_loop
  simp only []
  split
  · step as ⟨n, hn⟩
    step as ⟨b, hb⟩
    split
    · step
      step
      grind
    · simp; grind
  · simp; grind
termination_by nodes.length - i.val
decreasing_by scalar_decr_tac

@[step]
theorem valid_atoms_loop_spec (atoms : alloc.vec.Vec (alloc.vec.Vec Bool)) (edges a : Usize) :
    valid_atoms_loop atoms edges a ⦃ b => b = true ↔ ∀ k, a.val ≤ k → k < atoms.length →
      (atoms.val[k]!).length = edges.val ⦄ := by
  unfold valid_atoms_loop
  simp only []
  split
  · step as ⟨n, hn⟩
    split
    · simp; grind
    · step
      step
      grind
  · simp; grind
termination_by atoms.length - a.val
decreasing_by scalar_decr_tac

@[step]
theorem valid_formula_spec (f : Formula) (edges : Usize) :
    valid_formula f edges ⦃ b => b = true ↔ FormulaOk f edges.val ⦄ := by
  have key : FormulaOk f edges.val ↔ (f.root.val < f.nodes.length ∧
      f.nodes.length ≤ 1000000000 ∧
      (∀ i, 0 ≤ i → i < f.nodes.length → NodeOk f.atoms.length i f.nodes.val[i]!) ∧
      ∀ a, 0 ≤ a → a < f.atoms.length → (f.atoms.val[a]!).length = edges.val) :=
    ⟨fun h => ⟨h.1, h.2, fun i _ => h.3 i, fun a _ => h.4 a⟩,
     fun h => ⟨h.1, h.2.1, fun i => h.2.2.1 i (Nat.zero_le _), fun a => h.2.2.2 a (Nat.zero_le _)⟩⟩
  rw [key]
  unfold valid_formula
  simp only []
  split
  · simp; scalar_tac
  split
  · simp; scalar_tac
  step as ⟨b, hb⟩
  split
  · step
    grind
  · simp; grind

end kernel.kernel
