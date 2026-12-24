import Proofs.Rows
/-! Infinite runs that repeat a cycle, described by finitely many positions. -/
open Aeneas Aeneas.Std Result Spec

namespace kernel.kernel

/-- Position at time `t` in a word of length `n` that returns to `lo`. -/
def pos (n lo t : ℕ) : ℕ := if t < lo then t else lo + (t - lo) % (n - lo)

theorem pos_lt {n lo t : ℕ} (h : lo < n) : pos n lo t < n := by
  unfold pos
  split
  · omega
  · have := Nat.mod_lt (t - lo) (show 0 < n - lo by omega); omega

theorem pos_of_lt {n lo t : ℕ} (h : t < n) : pos n lo t = t := by
  unfold pos
  split
  · rfl
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem pos_succ {n lo t : ℕ} (h : lo < n) : pos n lo (t + 1) = after n lo (pos n lo t) := by
  unfold pos after
  by_cases h1 : t < lo
  · rw [ite_eq_left h1]
    by_cases h2 : t + 1 < lo
    · rw [ite_eq_left h2, ite_eq_left (by omega)]
    · rw [ite_eq_right h2, show t + 1 - lo = 0 by omega, Nat.zero_mod, ite_eq_left (by omega)]; omega
  · rw [ite_eq_right h1, ite_eq_right (by omega), show t + 1 - lo = (t - lo) + 1 by omega]
    have hp : 0 < n - lo := by omega
    have hm := Nat.mod_lt (t - lo) hp
    rw [Nat.add_mod]
    by_cases h2 : (t - lo) % (n - lo) + 1 < n - lo
    · rw [ite_eq_left (by omega)]
      by_cases h3 : n - lo = 1
      · omega
      · rw [Nat.mod_eq_of_lt (show 1 < n - lo by omega), Nat.mod_eq_of_lt h2]; omega
    · rw [ite_eq_right (by omega)]
      by_cases h3 : n - lo = 1
      · rw [h3]; omega
      · rw [Nat.mod_eq_of_lt (show 1 < n - lo by omega),
          show (t - lo) % (n - lo) + 1 = n - lo by omega, Nat.mod_self]; omega

theorem pos_add {n lo t : ℕ} (h : lo < n) :
    ∀ d, pos n lo t + d < n → pos n lo (t + d) = pos n lo t + d := by
  intro d
  induction d with
  | zero => intro _; rfl
  | succ d ih =>
    intro hd
    rw [← Nat.add_assoc, pos_succ h, ih (by omega), after, ite_eq_left (by omega)]
    omega

theorem pos_wrap {n lo t : ℕ} (h : lo < n) : pos n lo (t + (n - pos n lo t)) = lo := by
  have hlt := pos_lt (t := t) h
  obtain ⟨d, hd⟩ : ∃ d, n - pos n lo t = d + 1 := ⟨n - pos n lo t - 1, by omega⟩
  rw [hd, ← Nat.add_assoc, pos_succ h, pos_add h d (by omega), after, ite_eq_right (by omega)]

/-- The cycle, and only the cycle, is visited infinitely often. -/
theorem infOften_pos {n lo : ℕ} (h : lo < n) (P : ℕ → Prop) :
    InfOften (fun t => P (pos n lo t)) ↔ ∃ x, lo ≤ x ∧ x < n ∧ P x := by
  constructor
  · intro hi
    obtain ⟨t, ht, hp⟩ := hi lo
    refine ⟨pos n lo t, ?_, pos_lt h, hp⟩
    unfold pos; rw [ite_eq_right (by omega)]; omega
  · rintro ⟨x, h1, h2, hp⟩ i
    refine ⟨x + i * (n - lo), ?_, ?_⟩
    · have : i * 1 ≤ i * (n - lo) := Nat.mul_le_mul_left i (by omega)
      omega
    · have : pos n lo (x + i * (n - lo)) = x := by
        unfold pos
        rw [ite_eq_right (by omega), show x + i * (n - lo) - lo = (x - lo) + i * (n - lo) by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        omega
      simpa only [this] using hp

theorem eventually_pos {n lo : ℕ} (h : lo < n) (P : ℕ → Prop) :
    Eventually (fun t => P (pos n lo t)) ↔ ∀ x, lo ≤ x → x < n → P x := by
  have := infOften_pos h (fun x => ¬ P x)
  have key : Eventually (fun t => P (pos n lo t)) ↔ ¬ InfOften (fun t => ¬ P (pos n lo t)) := by
    simp only [Eventually, InfOften]; push Not; rfl
  rw [key, this]; push Not; rfl

theorem until_pos {n lo : ℕ} (h : lo < n) (X Y : ℕ → Prop) (t : ℕ) :
    UntilVal X Y n (UntilVal X Y n False lo) (pos n lo t) ↔
      ∃ j, t ≤ j ∧ Y (pos n lo j) ∧ ∀ k, t ≤ k → k < j → X (pos n lo k) := by
  set E := UntilVal X Y n False lo with hE
  have entry : UntilVal X Y n E lo ↔ E := by
    constructor
    · rintro (hw | ⟨he, _⟩)
      · exact Or.inl hw
      · exact he
    · rintro (hw | ⟨he, _⟩)
      · exact Or.inl hw
      · exact he.elim
  constructor
  · -- the entry value has a witness inside the cycle
    have inside : ∀ t x, pos n lo t = x →
        (∃ j, x ≤ j ∧ j < n ∧ Y j ∧ ∀ k, x ≤ k → k < j → X k) →
        ∃ j, t ≤ j ∧ Y (pos n lo j) ∧ ∀ k, t ≤ k → k < j → X (pos n lo k) := by
      rintro t x hx ⟨j, h1, h2, h3, h4⟩
      refine ⟨t + (j - x), by omega, ?_, fun k hk hk' => ?_⟩
      · rw [pos_add h _ (by omega), hx, show x + (j - x) = j by omega]; exact h3
      · have : pos n lo k = x + (k - t) := by
          have := pos_add (t := t) h (k - t) (by omega)
          rwa [show t + (k - t) = k by omega, hx] at this
        rw [this]; exact h4 _ (by omega) (by omega)
    rintro (hw | ⟨he, hx⟩)
    · exact inside t _ rfl hw
    · rcases he with hw | ⟨hf, _⟩
      · obtain ⟨j, h1, h2, h3⟩ := inside _ _ (pos_wrap (t := t) h) hw
        have hlt := pos_lt (t := t) h
        refine ⟨j, by omega, h2, fun k hk hk' => ?_⟩
        by_cases hkw : k < t + (n - pos n lo t)
        · have := pos_add (t := t) h (k - t) (by omega)
          rw [show t + (k - t) = k by omega] at this
          rw [this]; exact hx _ (by omega) (by omega)
        · exact h3 k (by omega) hk'
      · exact hf.elim
  · rintro ⟨j, h1, h2, h3⟩
    obtain ⟨d, rfl⟩ : ∃ d, j = t + d := ⟨j - t, by omega⟩
    clear h1
    induction d generalizing t with
    | zero => exact (untilVal_step (pos_lt h)).mpr (Or.inl h2)
    | succ d ih =>
      refine (untilVal_step (pos_lt h)).mpr (Or.inr ⟨h3 t le_rfl (by omega), ?_⟩)
      have := ih (t + 1) (by rwa [show t + 1 + d = t + (d + 1) by omega])
        (fun k hk hk' => h3 k (by omega) (by omega))
      rw [pos_succ h, after] at this
      split at this
      · exact this
      · have hl := pos_lt (t := t) h
        rw [show pos n lo t + 1 = n by omega, untilVal_last]
        exact entry.mp this

/-- The two-pass value is the meaning of until or release along the cycle. -/
theorem fix_pos {n lo : ℕ} (h : lo < n) (g : Bool) (X Y : ℕ → Prop) (t : ℕ) :
    FixVal g X Y n (FixVal g X Y n (g = true) lo) (pos n lo t) ↔
      if g then ∀ j, t ≤ j → Y (pos n lo j) ∨ ∃ k, t ≤ k ∧ k < j ∧ X (pos n lo k)
      else ∃ j, t ≤ j ∧ Y (pos n lo j) ∧ ∀ k, t ≤ k → k < j → X (pos n lo k) := by
  cases g
  · simpa [FixVal] using until_pos h X Y t
  · have := until_pos h (fun j => ¬ X j) (fun j => ¬ Y j) t
    simp only [FixVal, ite_true, not_not, not_true_eq_false]
    rw [this]; push Not
    constructor
    · intro hh j hj
      by_cases hy : Y (pos n lo j)
      · exact Or.inl hy
      · exact Or.inr (hh j hj hy)
    · intro hh j hj hy
      exact (hh j hj).resolve_left hy

end kernel.kernel
