import Proofs.Valid
import Proofs.Components
/-!
The Rust component search refines the abstract one. Two active nodes get the
same label iff each reaches the other through active nodes.
-/
open Aeneas Aeneas.Std Result Spec

attribute [-simp] List.getElem!_eq_getElem?_getD

namespace kernel.kernel

theorem RowsOk.le {row dst : alloc.vec.Vec Usize} {n : ℕ} (h : RowsOk row dst n) {u v : ℕ}
    (huv : u ≤ v) (hv : v ≤ n) : nth row u ≤ nth row v := by
  induction v, huv using Nat.le_induction with
  | base => exact le_rfl
  | succ v _ ih => exact (ih (by omega)).trans (h.mono v (by omega))

theorem RowsOk.lt_edges {row dst : alloc.vec.Vec Usize} {n : ℕ} (h : RowsOk row dst n) {u k : ℕ}
    (hu : u < n) (hk : k < nth row (u + 1)) : k < dst.length := by
  have := h.le (show u + 1 ≤ n from hu) le_rfl
  rw [h.last] at this; omega

/-- The subgraph of active nodes. -/
def gr {row dst : alloc.vec.Vec Usize} {n : ℕ} (h : RowsOk row dst n) (active : alloc.vec.Vec Bool) :
    Scc.Gr where
  row := nth row
  dst := nth dst
  act := bit active
  n := n
  mono := h.mono
  target := fun _ hu _ _ hk => h.target _ (h.lt_edges hu hk)

/-- The abstract state behind the Rust state. -/
def abs (s : Search) : Scc.St where
  pos := nth s.pos
  done := bit s.done
  label := nth s.label
  cur := nth s.cursor
  pend := nth s.pend
  np := s.np.val
  bound := nth s.bound
  nb := s.nb.val
  call := nth s.call
  nc := s.nc.val

structure Sized (n : ℕ) (s : Search) : Prop where
  pos : s.pos.length = n
  done : s.done.length = n
  label : s.label.length = n
  cursor : s.cursor.length = n
  pend : s.pend.length = n
  bound : s.bound.length = n
  call : s.call.length = n

theorem nth_set {v : alloc.vec.Vec Usize} {i x : Usize} {j : ℕ} (h : i.val < v.length) :
    nth (v.set i x) j = if j = i.val then x.val else nth v j := by
  simp only [nth, alloc.vec.Vec.set_val_eq, Vec.getElem!_set]
  by_cases e : j = i.val
  · subst e; rw [ite_eq_left ⟨rfl, h⟩, ite_eq_left rfl]
  · rw [ite_eq_right (by omega), ite_eq_right e]

theorem bit_set {v : alloc.vec.Vec Bool} {i : Usize} {x : Bool} {j : ℕ} (h : i.val < v.length) :
    bit (v.set i x) j ↔ if j = i.val then x = true else bit v j := by
  simp only [bit, alloc.vec.Vec.set_val_eq, Vec.getElem!_set]
  by_cases e : j = i.val
  · subst e; rw [ite_eq_left ⟨rfl, h⟩]; simp
  · rw [ite_eq_right (by omega), ite_eq_right e]

@[simp] theorem set_len {α : Type _} (v : alloc.vec.Vec α) (i : Usize) (x : α) :
    (v.set i x).length = v.length := by simp

/-! ### Termination: remaining edges plus the length of the path -/

def sumTo (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => sumTo f n + f n

theorem sumTo_le {f g : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, g i ≤ f i) : sumTo g n ≤ sumTo f n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => have := ih (fun i hi => h i (by omega)); have := h n (by omega); simp only [sumTo]; omega

theorem sumTo_lt {f g : ℕ → ℕ} {n j d : ℕ} (h : ∀ i < n, g i ≤ f i) (hj : j < n) (hd : g j + d ≤ f j) :
    sumTo g n + d ≤ sumTo f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sumTo]
    rcases Nat.lt_or_ge j n with hlt | hge
    · have := ih (fun i hi => h i (by omega)) hlt; have := h n (by omega); omega
    · have : j = n := by omega
      subst this
      have := sumTo_le (fun i (hi : i < j) => h i (by omega)); omega

/-- Work left at one node. -/
def left (G : Scc.Gr) (s : Scc.St) (v : ℕ) : ℕ :=
  if s.pos v = 0 then G.row (v + 1) - G.row v + 2 else G.row (v + 1) - s.cur v

def fuel (G : Scc.Gr) (s : Scc.St) : ℕ := sumTo (left G s) G.n + s.nc

section
variable {row dst : alloc.vec.Vec Usize} {n : ℕ} {h : RowsOk row dst n} {active : alloc.vec.Vec Bool}

@[step]
theorem enter_spec (s : Search) (v : Usize) (sz : Sized n s) (hr : row.length = n + 1) (hv : v.val < n)
    (hnp : s.np.val < n) (hnb : s.nb.val < n) (hnc : s.nc.val < n) :
    enter row s v ⦃ r => Sized n r ∧ abs r = Scc.Inv.enter (gr h active) (abs s) v.val ⦄ := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := sz
  unfold enter
  step as ⟨_, b1, e1⟩
  step as ⟨_, b2, e2⟩
  step as ⟨_, b3, e3⟩
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨_, b4, e4⟩
  step as ⟨i3, hi3⟩
  step as ⟨_, b5, e5⟩
  subst e1 e2 e3 e4 e5
  refine ⟨⟨by simpa using s1, s2, s3, by simpa using s4, by simpa using s5, by simpa using s6,
    by simpa using s7⟩, ?_⟩
  unfold abs Scc.Inv.enter
  simp only [Scc.St.mk.injEq]
  refine ⟨?_, trivial, trivial, ?_, ?_, hi, ?_, hi1, ?_, hi2⟩ <;> funext x <;>
    rw [nth_set (by omega)] <;> simp [hi, hi3, gr]

theorem merge_loop_spec (s : Search) (at' : Usize) {ex : ℕ → Prop} (sz : Sized n s)
    (inv : Scc.Inv (gr h active) ex (abs s)) (hc : 0 < s.nc.val) (hat : at'.val < s.np.val)
    (hreach : (gr h active).Reach (nth s.call (s.nc.val - 1)) (nth s.pend at'.val)) :
    merge_loop s at' ⦃ a b c d e f g nb i j =>
      a = s.pos ∧ b = s.done ∧ c = s.label ∧ d = s.cursor ∧ e = s.pend ∧ f = s.np ∧ g = s.bound ∧
      i = s.call ∧ j = s.nc ∧ 0 < nb.val ∧ nth s.bound (nb.val - 1) ≤ at'.val ∧
      Scc.Inv (gr h active) ex { abs s with nb := nb.val } ⦄ := by
  unfold merge_loop
  have h1 := inv.nb_pos hc
  have h2 : s.nb.val ≤ s.np.val := inv.nb_le
  have h3 : s.np.val ≤ n := inv.np_le
  have h1' : 0 < s.nb.val := h1
  have hb := sz.bound
  step as ⟨i, hi⟩
  step as ⟨x, hx⟩
  have hx' : x.val = nth s.bound (s.nb.val - 1) := by rw [hx, hi]
  split
  · obtain ⟨h4, h5⟩ := inv.merge_step (at' := at'.val) hc hat hreach (by
      show at'.val < nth s.bound (s.nb.val - 1); scalar_tac)
    have h4' : 2 ≤ s.nb.val := h4
    have e : ({ abs s with nb := (abs s).nb - 1 } : Scc.St) = abs { s with nb := i } := by
      simp only [abs, hi]
    rw [e] at h5
    exact merge_loop_spec { s with nb := i } at' ⟨sz.1, sz.2, sz.3, sz.4, sz.5, sz.6, sz.7⟩ h5 hc hat hreach
  · simp only [WP.spec_ok, WP.uncurry']
    refine ⟨by trivial, by trivial, by trivial, by trivial, by trivial, by trivial, by trivial, by trivial, by trivial, h1', by scalar_tac, inv⟩
termination_by s.nb.val
decreasing_by scalar_decr_tac

theorem merge_spec (s : Search) (at' : Usize) {ex : ℕ → Prop} (sz : Sized n s)
    (inv : Scc.Inv (gr h active) ex (abs s)) (hc : 0 < s.nc.val) (hat : at'.val < s.np.val)
    (hreach : (gr h active).Reach (nth s.call (s.nc.val - 1)) (nth s.pend at'.val)) :
    merge s at' ⦃ r => Sized n r ∧ Scc.Inv (gr h active) ex (abs r) ∧
      abs r = { abs s with nb := r.nb.val } ∧ nth r.bound (r.nb.val - 1) ≤ at'.val ⦄ := by
  unfold merge
  step with merge_loop_spec s at' sz inv hc hat hreach as
    ⟨a, b, c, d, e, f, g, nb, i, j, e1, e2, e3, e4, e5, e6, e7, e8, e9, h1, h2, h3⟩
  subst e1 e2 e3 e4 e5 e6 e7 e8 e9
  exact ⟨⟨sz.1, sz.2, sz.3, sz.4, sz.5, sz.6, sz.7⟩, h3, rfl, h2⟩

theorem close_loop_spec (s : Search) (v i : Usize) (b : ℕ) (sz : Sized n s) (hnp : s.np.val ≤ n)
    (hp : ∀ j < s.np.val, nth s.pend j < n) (hb : b ≤ i.val) (hi : i.val ≤ s.np.val)
    (done0 : ℕ → Prop) (label0 : ℕ → ℕ)
    (hd : ∀ x, bit s.done x ↔ done0 x ∨ ∃ j, b ≤ j ∧ j < i.val ∧ nth s.pend j = x)
    (hl1 : ∀ j, b ≤ j → j < i.val → nth s.label (nth s.pend j) = v.val)
    (hl2 : ∀ x, (∀ j, b ≤ j → j < i.val → nth s.pend j ≠ x) → nth s.label x = label0 x) :
    close_loop s v i ⦃ c1 c2 c3 c4 c5 c6 c7 c8 c9 =>
      c1 = s.pos ∧ c4 = s.cursor ∧ c5 = s.pend ∧ c6 = s.bound ∧ c7 = s.nb ∧ c8 = s.call ∧ c9 = s.nc ∧
      c2.length = n ∧ c3.length = n ∧
      (∀ x, bit c2 x ↔ done0 x ∨ ∃ j, b ≤ j ∧ j < s.np.val ∧ nth s.pend j = x) ∧
      (∀ j, b ≤ j → j < s.np.val → nth c3 (nth s.pend j) = v.val) ∧
      (∀ x, (∀ j, b ≤ j → j < s.np.val → nth s.pend j ≠ x) → nth c3 x = label0 x) ⦄ := by
  unfold close_loop
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := sz
  split
  · have hlt : i.val < s.np.val := by scalar_tac
    step as ⟨u, hu⟩
    have hun : u.val < n := by rw [hu]; exact hp i.val hlt
    step as ⟨_, b1, e1⟩
    step as ⟨_, b2, e2⟩
    step as ⟨i1, hi1⟩
    subst e1 e2
    have hu' : nth s.pend i.val = u.val := by rw [hu]
    refine close_loop_spec { s with done := s.done.set u true, label := s.label.set u v } v i1 b
      ⟨s1, by simpa using s2, by simpa using s3, s4, s5, s6, s7⟩ hnp hp (by omega) (by
        show i1.val ≤ s.np.val; omega) done0 label0 ?_ ?_ ?_
    · intro x
      rw [bit_set (by omega)]
      split
      · rename_i e
        simp only [true_iff]
        exact Or.inr ⟨i.val, hb, by omega, by rw [hu', e]⟩
      · rename_i e
        rw [hd]
        constructor
        · rintro (h | ⟨j, h1, h2, h3⟩)
          · exact Or.inl h
          · exact Or.inr ⟨j, h1, by omega, h3⟩
        · rintro (h | ⟨j, h1, h2, h3⟩)
          · exact Or.inl h
          · refine Or.inr ⟨j, h1, ?_, h3⟩
            have : j ≠ i.val := by rintro rfl; rw [hu'] at h3; omega
            omega
    · intro j h1 h2
      rw [nth_set (by omega)]
      split
      · rfl
      · rename_i e
        refine hl1 j h1 ?_
        have : j ≠ i.val := by rintro rfl; exact e hu'
        omega
    · intro x hx
      have hne : x ≠ u.val := by
        rintro rfl; exact hx i.val hb (by omega) hu'
      rw [nth_set (by omega), ite_eq_right hne]
      exact hl2 x (fun j h1 h2 => hx j h1 (by omega))
  · have : i.val = s.np.val := by scalar_tac
    simp only [WP.spec_ok, WP.uncurry']
    rw [← this]
    refine ⟨by trivial, by trivial, by trivial, by trivial, by trivial, by trivial, by trivial, s2, s3, hd, hl1, hl2⟩
termination_by s.np.val - i.val
decreasing_by
  trace_state
  sorry

theorem close_spec (s : Search) (b v : Usize) (sz : Sized n s)
    (inv : Scc.Inv (gr h active) (fun _ => False) (abs s)) (hc : 0 < s.nc.val)
    (hf : nth s.cursor (nth s.call (s.nc.val - 1)) = nth row (nth s.call (s.nc.val - 1) + 1))
    (he : nth s.pos (nth s.call (s.nc.val - 1)) = b.val + 1)
    (hb : b.val = nth s.bound (s.nb.val - 1)) (hv : v.val = nth s.call (s.nc.val - 1))
    (s' : Search) (hs' : s' = { s with nc := s'.nc }) (hnc : s'.nc.val = s.nc.val - 1) :
    close s' b v ⦃ r => Sized n r ∧ Scc.Inv (gr h active) (fun _ => False) (abs r) ∧
      r.pos = s.pos ∧ r.cursor = s.cursor ∧ r.nc = s'.nc ⦄ := by
  have h1 := inv.nb_pos hc
  have h1' : 0 < s.nb.val := h1
  have hbn := inv.bound_lt (s.nb.val - 1) (show s.nb.val - 1 < s.nb.val by omega)
  have hbn' : b.val < s.np.val := by rw [hb]; exact hbn
  have e1 : s'.pos = s.pos := by rw [hs']
  have e2 : s'.done = s.done := by rw [hs']
  have e3 : s'.label = s.label := by rw [hs']
  have e4 : s'.cursor = s.cursor := by rw [hs']
  have e5 : s'.pend = s.pend := by rw [hs']
  have e6 : s'.bound = s.bound := by rw [hs']
  have e7 : s'.call = s.call := by rw [hs']
  have e8 : s'.np = s.np := by rw [hs']
  have e9 : s'.nb = s.nb := by rw [hs']
  unfold close
  step with close_loop_spec (n := n) s' v b b.val
    ⟨e1 ▸ sz.1, e2 ▸ sz.2, e3 ▸ sz.3, e4 ▸ sz.4, e5 ▸ sz.5, e6 ▸ sz.6, e7 ▸ sz.7⟩
    (by rw [e8]; exact inv.np_le) (by rw [e8, e5]; exact fun j hj => (inv.pend_ok j hj).2.1) le_rfl
    (by rw [e8]; omega) (bit s.done) (nth s.label)
    (by intro x; rw [e2]; exact ⟨Or.inl, fun h => h.resolve_right (by rintro ⟨j, h1, h2, _⟩; omega)⟩)
    (fun j h1 h2 => by omega) (fun x _ => by rw [e3]) as
    ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, q1, q4, q5, q6, q7, q8, q9, l2, l3, hd, hl1, hl2⟩
  subst q1 q4 q5 q6 q7 q8 q9
  rw [e5, e8] at hd hl1 hl2
  step as ⟨i2, hi2⟩
  have key := inv.close_inv (done' := bit c2) (label' := nth c3) hc hf
    (he.trans (by rw [hb]; rfl))
    (by intro x; rw [hd x]; show _ ↔ _ ∨ ∃ i, nth s.bound (s.nb.val - 1) ≤ i ∧ _; rw [← hb]; rfl)
    (by intro i h1 h2; exact (hl1 i (by rw [hb]; exact h1) h2).trans hv)
    (by intro x hx; refine hl2 x (fun j h1 h2 => hx j ?_ h2); show nth s.bound (s.nb.val - 1) ≤ j; rw [← hb]; exact h1)
  trace_state
  refine ⟨⟨e1 ▸ sz.1, l2, l3, e4 ▸ sz.4, e5 ▸ sz.5, e6 ▸ sz.6, e7 ▸ sz.7⟩, ?_, e1, e4, rfl⟩
  have : abs { s' with done := c2, label := c3, np := b, nb := i2 } =
      Scc.Inv.close (abs s) (nth s.bound (s.nb.val - 1)) (nth s.call (s.nc.val - 1)) (bit c2) (nth c3) := by
    simp only [abs, Scc.Inv.close, e1, e4, e5, e6, e7, hnc, hi2, e9, hb]
  rw [this]; exact key

end
end kernel.kernel
