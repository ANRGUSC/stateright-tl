import Proofs.Valid
/-! The rows of truth values that replay computes for a finite word. -/
open Aeneas Aeneas.Std Result Spec

namespace kernel.kernel

theorem bool_vec_push_len {α : Type _} (v : alloc.vec.Vec α) (i n : ℕ) (h : v.length = i) (hi : i < n)
    (hn : n ≤ Usize.max) : v.val.length < Usize.max := by
  have : v.val.length = i := h
  omega

@[step]
theorem atom_row_loop_spec (table : alloc.vec.Vec Bool) (word : alloc.vec.Vec Usize)
    (out : alloc.vec.Vec Bool) (i : Usize) (hw : ∀ j < word.length, nth word j < table.length)
    (hi : i.val ≤ word.length) (hl : out.length = i.val)
    (ho : ∀ j < i.val, out.val[j]! = table.val[nth word j]!) :
    atom_row_loop table word out i ⦃ r => r.length = word.length ∧
      ∀ j < word.length, r.val[j]! = table.val[nth word j]! ⦄ := by
  unfold atom_row_loop
  simp only []
  split
  · step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step as ⟨out1, h1, h2⟩
    step
    step
    · intro j hj
      rw [h1, Vec.getElem!_push]
      grind
    grind
  · simp; grind
termination_by word.length - i.val
decreasing_by scalar_decr_tac

@[step]
theorem not_row_loop_spec (x out : alloc.vec.Vec Bool) (i : Usize)
    (hi : i.val ≤ x.length) (hl : out.length = i.val)
    (ho : ∀ j < i.val, out.val[j]! = !x.val[j]!) :
    not_row_loop x out i ⦃ r => r.length = x.length ∧
      ∀ j < x.length, r.val[j]! = !x.val[j]! ⦄ := by
  unfold not_row_loop
  simp only []
  split
  · step as ⟨y, hy⟩
    step as ⟨out1, h1, h2⟩
    step
    step
    · intro j hj
      rw [h1, Vec.getElem!_push]
      grind
    grind
  · simp; grind
termination_by x.length - i.val
decreasing_by scalar_decr_tac

@[step]
theorem and_row_loop_spec (x y out : alloc.vec.Vec Bool) (i : Usize) (hy : y.length = x.length)
    (hi : i.val ≤ x.length) (hl : out.length = i.val)
    (ho : ∀ j < i.val, out.val[j]! = (x.val[j]! && y.val[j]!)) :
    and_row_loop x y out i ⦃ r => r.length = x.length ∧
      ∀ j < x.length, r.val[j]! = (x.val[j]! && y.val[j]!) ⦄ := by
  unfold and_row_loop
  simp only []
  split
  · step as ⟨a, ha⟩
    split
    · step as ⟨b, hb⟩
      step as ⟨out1, h1, h2⟩
      step
      step
      · intro j hj
        rw [h1, Vec.getElem!_push]
        grind
      grind
    · step as ⟨out1, h1, h2⟩
      step
      step
      · intro j hj
        rw [h1, Vec.getElem!_push]
        grind
      grind
  · simp; grind
termination_by x.length - i.val
decreasing_by all_goals scalar_decr_tac

@[step]
theorem or_row_loop_spec (x y out : alloc.vec.Vec Bool) (i : Usize) (hy : y.length = x.length)
    (hi : i.val ≤ x.length) (hl : out.length = i.val)
    (ho : ∀ j < i.val, out.val[j]! = (x.val[j]! || y.val[j]!)) :
    or_row_loop x y out i ⦃ r => r.length = x.length ∧
      ∀ j < x.length, r.val[j]! = (x.val[j]! || y.val[j]!) ⦄ := by
  unfold or_row_loop
  simp only []
  split
  · step as ⟨a, ha⟩
    split
    · step as ⟨out1, h1, h2⟩
      step
      step
      · intro j hj
        rw [h1, Vec.getElem!_push]
        grind
      grind
    · step as ⟨b, hb⟩
      step as ⟨out1, h1, h2⟩
      step
      step
      · intro j hj
        rw [h1, Vec.getElem!_push]
        grind
      grind
  · simp; grind
termination_by x.length - i.val
decreasing_by all_goals scalar_decr_tac

/-- The position after `j` in a word of length `n` that returns to `lo`. -/
def after (n lo j : ℕ) : ℕ := if j + 1 < n then j + 1 else lo

@[step]
theorem next_row_loop_spec (x : alloc.vec.Vec Bool) (lo : Usize) (out : alloc.vec.Vec Bool)
    (i : Usize) (hlo : lo.val < x.length)
    (hi : i.val ≤ x.length) (hl : out.length = i.val)
    (ho : ∀ j < i.val, out.val[j]! = x.val[after x.length lo.val j]!) :
    next_row_loop x lo out i ⦃ r => r.length = x.length ∧
      ∀ j < x.length, r.val[j]! = x.val[after x.length lo.val j]! ⦄ := by
  unfold next_row_loop
  simp only []
  split
  · step as ⟨i2, hi2⟩
    have key : (if i2 < x.len then do
        let b ← x.index_usize i2
        out.push b
      else do
        let b ← x.index_usize lo
        out.push b) ⦃ w => w.val = out.val ++ [x.val[after x.length lo.val i.val]!] ∧
          w.length = out.length + 1 ⦄ := by
      split
      · step as ⟨b, hb⟩
        step as ⟨w, h1, h2⟩
        refine ⟨?_, h2⟩
        rw [h1, hb, after, ite_eq_left (by scalar_tac), hi2]
      · step as ⟨b, hb⟩
        step as ⟨w, h1, h2⟩
        refine ⟨?_, h2⟩
        rw [h1, hb, after, ite_eq_right (by scalar_tac)]
    step with key as ⟨out1, h1, h2⟩
    step
    · intro j hj
      rw [h1, Vec.getElem!_push]
      split
      · exact ho j (by grind)
      · rw [ite_eq_left (by grind)]
        congr 2
        grind
    trace_state
    sorry
  · have : i.val = x.length := by scalar_tac
    simp only [WP.spec_ok]
    exact ⟨by omega, fun j hj => ho j (by omega)⟩
termination_by x.length - i.val
decreasing_by scalar_decr_tac

/-- Value of an until at `i` if it has the value `v` after the last of `n` positions. -/
def UntilVal (X Y : ℕ → Prop) (n : ℕ) (v : Prop) (i : ℕ) : Prop :=
  (∃ j, i ≤ j ∧ j < n ∧ Y j ∧ ∀ k, i ≤ k → k < j → X k) ∨ (v ∧ ∀ k, i ≤ k → k < n → X k)

theorem untilVal_last {X Y n v} : UntilVal X Y n v n ↔ v := by
  constructor
  · rintro (⟨j, h1, h2, _⟩ | h)
    · omega
    · exact h.1
  · exact fun h => Or.inr ⟨h, fun k h1 h2 => by omega⟩

theorem untilVal_step {X Y : ℕ → Prop} {n v i} (h : i < n) :
    UntilVal X Y n v i ↔ Y i ∨ (X i ∧ UntilVal X Y n v (i + 1)) := by
  constructor
  · rintro (⟨j, h1, h2, h3, h4⟩ | ⟨h1, h2⟩)
    · rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · exact Or.inl h3
      · exact Or.inr ⟨h4 i le_rfl hlt, Or.inl ⟨j, hlt, h2, h3, fun k hk => h4 k (by omega)⟩⟩
    · exact Or.inr ⟨h2 i le_rfl h, Or.inr ⟨h1, fun k hk => h2 k (by omega)⟩⟩
  · rintro (hy | ⟨hx, ⟨j, h1, h2, h3, h4⟩ | ⟨h1, h2⟩⟩)
    · exact Or.inl ⟨i, le_rfl, h, hy, fun k _ _ => by omega⟩
    · refine Or.inl ⟨j, by omega, h2, h3, fun k hk hk' => ?_⟩
      rcases Nat.eq_or_lt_of_le hk with rfl | hlt
      · exact hx
      · exact h4 k hlt hk'
    · refine Or.inr ⟨h1, fun k hk hk' => ?_⟩
      rcases Nat.eq_or_lt_of_le hk with rfl | hlt
      · exact hx
      · exact h2 k hlt hk'

/-- Until, or its dual release. -/
def FixVal (greatest : Bool) (X Y : ℕ → Prop) (n : ℕ) (v : Prop) (i : ℕ) : Prop :=
  if greatest then ¬ UntilVal (fun j => ¬ X j) (fun j => ¬ Y j) n (¬ v) i
  else UntilVal X Y n v i

theorem fixVal_last {g X Y n v} : FixVal g X Y n v n ↔ v := by
  cases g <;> simp [FixVal, untilVal_last]

theorem fixVal_step {g : Bool} {X Y : ℕ → Prop} {n v i} (h : i < n) :
    FixVal g X Y n v i ↔
      if g then Y i ∧ (X i ∨ FixVal g X Y n v (i + 1)) else Y i ∨ (X i ∧ FixVal g X Y n v (i + 1)) := by
  cases g <;> simp only [FixVal, Bool.false_eq_true, ite_true, ite_false]
  · exact untilVal_step h
  · rw [untilVal_step h]; tauto

@[step]
theorem sweep_loop_spec (x y : alloc.vec.Vec Bool) (g : Bool) (low : Usize)
    (out : alloc.vec.Vec Bool) (value : Bool) (i : Usize) (last : Prop)
    (hy : y.length = x.length) (ho : out.length = x.length) (hi : i.val ≤ x.length)
    (hlow : low.val ≤ i.val)
    (hv : value = true ↔ FixVal g (fun j => x.val[j]! = true) (fun j => y.val[j]! = true) x.length last i.val) :
    sweep_loop x y g low out value i ⦃ v r => r.length = x.length ∧
      (v = true ↔ FixVal g (fun j => x.val[j]! = true) (fun j => y.val[j]! = true) x.length last low.val) ∧
      (∀ j, low.val ≤ j → j < i.val → (r.val[j]! = true ↔
        FixVal g (fun j => x.val[j]! = true) (fun j => y.val[j]! = true) x.length last j)) ∧
      ∀ j, i.val ≤ j → r.val[j]! = out.val[j]! ⦄ := by
  unfold sweep_loop
  split
  · step as ⟨i1, hi1, hi1'⟩
    have hlt : i1.val < x.length := by scalar_tac
    have key : (if g then do
          let b ← y.index_usize i1
          if b then do
            let b1 ← x.index_usize i1
            if b1 then ok true else ok value
          else ok false
        else do
          let b ← y.index_usize i1
          if b then ok true
          else do
            let b1 ← x.index_usize i1
            if b1 then ok value else ok false) ⦃ v =>
          v = true ↔ FixVal g (fun j => x.val[j]! = true) (fun j => y.val[j]! = true) x.length last i1.val ⦄ := by
      rw [show i.val = i1.val + 1 by scalar_tac] at hv
      rw [fixVal_step hlt, ← hv]
      split
      · step as ⟨b, hb⟩
        split
        · step as ⟨b1, hb1⟩
          split <;> simp_all
        · simp_all
      · step as ⟨b, hb⟩
        split
        · simp_all
        · step as ⟨b1, hb1⟩
          split <;> simp_all
    step with key as ⟨v1, hv1⟩
    step as ⟨_, back, hback⟩
    step as ⟨v, r, h1, h2, h3, h4⟩
    trace_state
    all_goals sorry
    stop
    refine ⟨h1, h2, fun j hj hj' => ?_, fun j hj => ?_⟩
    · by_cases hji : j < i1.val
      · exact h3 j hj hji
      · have : j = i1.val := by scalar_tac
        subst this
        rw [h4 _ le_rfl, hback]
        simp only [alloc.vec.Vec.set_val_eq, Vec.getElem!_set]
        rw [ite_eq_left ⟨rfl, by scalar_tac⟩]
        exact hv1
    · rw [h4 j (by scalar_tac), hback]
      simp only [alloc.vec.Vec.set_val_eq, Vec.getElem!_set]
      rw [ite_eq_right (by scalar_tac)]
  · have : i.val = low.val := by scalar_tac
    simp only [WP.spec_ok]
    rw [← this]
    exact ⟨ho, hv, fun j h1 h2 => by omega, fun j _ => rfl⟩
termination_by i.val
decreasing_by scalar_decr_tac

/-- One pass over the cycle finds the value at its entry, and with that value a
second pass fills the row. -/
@[step]
theorem fixpoint_row_spec (x y : alloc.vec.Vec Bool) (g : Bool) (lo : Usize)
    (hy : y.length = x.length) (hlo : lo.val ≤ x.length) :
    fixpoint_row x y g lo ⦃ r => r.length = x.length ∧ ∀ j < x.length, (r.val[j]! = true ↔
      FixVal g (fun j => x.val[j]! = true) (fun j => y.val[j]! = true) x.length
        (FixVal g (fun j => x.val[j]! = true) (fun j => y.val[j]! = true) x.length (g = true) lo.val) j) ⦄ := by
  unfold fixpoint_row sweep
  simp only []
  step as ⟨out, ho, ho'⟩
  step with sweep_loop_spec x y g lo out g x.len (g = true) as ⟨entry, out1, h1, h2, h3, h4⟩
  · simp [fixVal_last]
  step with sweep_loop_spec x y g 0#usize out1 entry x.len
    (FixVal g (fun j => x.val[j]! = true) (fun j => y.val[j]! = true) x.length (g = true) lo.val)
    as ⟨v, r, h5, h6, h7, h8⟩
  · simp [fixVal_last, h2]
  exact ⟨h5, fun j hj => h7 j (by simp) (by simpa using hj)⟩

end kernel.kernel
