import Proofs.Basic
open Aeneas Aeneas.Std Result
namespace kernel.kernel
set_option linter.dupNamespace false
#check @alloc.vec.Vec.push_spec
#check @WP.spec_mono

@[step]
theorem all_below_loop_spec (v : alloc.vec.Vec Std.Usize) (n i : Std.Usize) :
    all_below_loop v n i ⦃ b => b = true ↔ ∀ j, i.val ≤ j → j < v.length → (v.val[j]!).val < n.val ⦄ := by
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
end kernel.kernel
