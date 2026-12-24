import Aeneas
import Kernel
/-! Shared lemmas about vectors, and tactic setup for the translated kernel. -/
open Aeneas Aeneas.Std Result

namespace kernel.kernel

instance : Inhabited Node := ⟨.Const false⟩
instance : Inhabited Class := ⟨⟨false, alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩⟩
instance : Inhabited Branch :=
  ⟨⟨0#usize, alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩⟩
instance : Inhabited Leaf := ⟨⟨0#usize, alloc.vec.Vec.new _⟩⟩
instance {α} : Inhabited (alloc.vec.Vec α) := ⟨alloc.vec.Vec.new _⟩

end kernel.kernel

namespace Vec

theorem getElem!_set {α} [Inhabited α] (l : List α) (i j : ℕ) (x : α) :
    (l.set i x)[j]! = if i = j ∧ i < l.length then x else l[j]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set]
  split_ifs <;> first | omega | simp_all

theorem getElem!_push {α} [Inhabited α] (l : List α) (x : α) (j : ℕ) :
    (l ++ [x])[j]! = if j < l.length then l[j]! else if j = l.length then x else default := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append]
  split_ifs with h1 h2 <;> simp_all
  have : j - l.length ≠ 0 := by omega
  rcases h : j - l.length with _ | k <;> simp_all

theorem getElem!_replicate {α} [Inhabited α] (n j : ℕ) (x : α) :
    (List.replicate n x)[j]! = if j < n then x else default := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs <;> simp

/-- Indexing, stated without a bound in the result. -/
theorem index_spec {α : Type _} [Inhabited α] (v : alloc.vec.Vec α) (i : Usize)
    (h : i.val < v.length) : v.index_usize i ⦃ x => x = v.val[i.val]! ⦄ := by
  have := alloc.vec.Vec.index_usize_spec v i h
  refine WP.spec_mono this ?_
  intro x hx
  subst hx
  exact (getElem!_pos v.val i.val h).symm

theorem index_mut_spec {α : Type _} (v : alloc.vec.Vec α) (i : Usize)
    (h : i.val < v.length) : v.index_mut_usize i ⦃ x y => y = v.set i ⦄ := by
  refine WP.spec_mono (alloc.vec.Vec.index_mut_usize_spec v i h) ?_
  rintro ⟨x, y⟩ hx
  exact hx.2

theorem push_spec {α : Type _} (v : alloc.vec.Vec α) (x : α) (h : v.val.length < Usize.max) :
    v.push x ⦃ w => w.val = v.val ++ [x] ∧ w.length = v.length + 1 ⦄ := by
  refine WP.spec_mono (alloc.vec.Vec.push_spec v x h) ?_
  intro w hw
  simp_all

/-- Comparisons of machine integers as facts about natural numbers. They keep
large contexts away from `scalar_tac`. -/
theorem us_eq {a b : Usize} : a = b ↔ a.val = b.val :=
  ⟨fun h => by rw [h], fun h => UScalar.eq_of_val_eq h⟩
theorem uv_eq {ty} {a b : UScalar ty} : a = b ↔ a.val = b.val :=
  ⟨fun h => by rw [h], fun h => UScalar.eq_of_val_eq h⟩
theorem us_lt {a b : Usize} : a < b ↔ a.val < b.val := UScalar.lt_equiv a b
theorem us_le {a b : Usize} : a ≤ b ↔ a.val ≤ b.val := UScalar.le_equiv a b

end Vec
attribute [-step] alloc.vec.Vec.index_usize_spec alloc.vec.Vec.index_mut_usize_spec
  alloc.vec.Vec.push_spec
attribute [step] Vec.index_spec Vec.index_mut_spec Vec.push_spec
