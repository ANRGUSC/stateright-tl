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
decreasing_by have : (1#usize).val = 1 := rfl; omega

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
decreasing_by have : (1#usize).val = 1 := rfl; omega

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
  refine ⟨⟨e1 ▸ sz.1, l2, l3, e4 ▸ sz.4, e5 ▸ sz.5, e6 ▸ sz.6, e7 ▸ sz.7⟩, ?_, e1, e4⟩
  have : abs { s' with done := c2, label := c3, np := b, nb := i2 } =
      Scc.Inv.close (abs s) (nth s.bound (s.nb.val - 1)) (nth s.call (s.nc.val - 1)) (bit c2) (nth c3) := by
    simp only [abs, Scc.Inv.close, e1, e4, e5, e6, e7, hnc, hi2, e9, hb]
  rw [this]; exact key

/-! ### One step of the search -/

/-- What a step preserves and how much work it does. -/
structure Stepped (h : RowsOk row dst n) (active : alloc.vec.Vec Bool) (s r : Search) : Prop where
  sized : Sized n r
  inv : Scc.Inv (gr h active) (fun _ => False) (abs r)
  seen : ∀ v < n, nth s.pos v ≠ 0 → nth r.pos v ≠ 0
  fuel : fuel (gr h active) (abs r) < fuel (gr h active) (abs s)

theorem fuel_advance {G : Scc.Gr} {s : Scc.St} {u : ℕ} (hu : u < G.n) (hp : s.pos u ≠ 0)
    (hk : s.cur u < G.row (u + 1)) :
    fuel G { s with cur := fun v => if v = u then s.cur v + 1 else s.cur v } + 1 ≤ fuel G s := by
  unfold fuel
  have := sumTo_lt (f := left G s)
    (g := left G { s with cur := fun v => if v = u then s.cur v + 1 else s.cur v }) (n := G.n)
    (j := u) (d := 1) (fun i _ => by
      simp only [left]
      split
      · exact le_rfl
      · split <;> omega) hu (by simp only [left, hp, ite_false, ite_true]; omega)
  simp only [] at this ⊢; omega

theorem fuel_enter {G : Scc.Gr} {s : Scc.St} {v : ℕ} (hv : v < G.n) (hp : s.pos v = 0) :
    fuel G (Scc.Inv.enter G s v) < fuel G s := by
  unfold fuel
  have := sumTo_lt (f := left G s) (g := left G (Scc.Inv.enter G s v)) (n := G.n)
    (j := v) (d := 2) (fun i _ => by
      simp only [left, Scc.Inv.enter]
      by_cases e : i = v
      · subst e; simp [hp]
      · simp only [e, ite_false]; exact le_rfl) hv (by simp [left, Scc.Inv.enter, hp])
  have e : (Scc.Inv.enter G s v).nc = s.nc + 1 := rfl
  omega

theorem fuel_congr {G : Scc.Gr} {s r : Scc.St} (h1 : r.pos = s.pos) (h2 : r.cur = s.cur) :
    fuel G r + s.nc = fuel G s + r.nc := by
  have : left G r = left G s := by funext v; simp only [left, h1, h2]
  unfold fuel; rw [this]; omega

@[step]
theorem advance_spec (s : Search) (sz : Sized n s) (ha : active.length = n)
    (inv : Scc.Inv (gr h active) (fun _ => False) (abs s)) (hc : 0 < s.nc.val) :
    advance row dst active s ⦃ r => Stepped h active s r ⦄ := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := id sz
  have hr := h.length
  have hncn : s.nc.val ≤ n := inv.nc_le.trans inv.np_le
  have hnbn : s.nb.val ≤ n := inv.nb_le.trans inv.np_le
  have hnpn : s.np.val ≤ n := inv.np_le
  have hnb : 0 < s.nb.val := inv.nb_pos hc
  obtain ⟨t1, t2, t3⟩ := inv.call_ok (s.nc.val - 1) (show s.nc.val - 1 < s.nc.val by omega)
  have t1 : nth s.call (s.nc.val - 1) < n := t1
  have t3 : nth s.pos (nth s.call (s.nc.val - 1)) ≠ 0 := t3
  obtain ⟨c1, c2⟩ := inv.cur_ok _ t1 t3
  have c1 : nth row (nth s.call (s.nc.val - 1)) ≤ nth s.cursor (nth s.call (s.nc.val - 1)) := c1
  have c2 : nth s.cursor (nth s.call (s.nc.val - 1)) ≤ nth row (nth s.call (s.nc.val - 1) + 1) := c2
  unfold advance
  step as ⟨i, hi⟩
  step as ⟨v, hv⟩
  have hv' : v.val = nth s.call (s.nc.val - 1) := by rw [hv, hi]
  have hvn : v.val < n := by omega
  rw [← hv'] at t3 c1 c2
  step as ⟨k, hk⟩
  have hk' : k.val = nth s.cursor v.val := by rw [hk]
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  have hi2' : i2.val = nth row (v.val + 1) := by rw [hi2, hi1]
  split
  · have hlt : k.val < nth row (v.val + 1) := by rw [← hi2']; exact Vec.us_lt.mp ‹k < i2›
    have hke : k.val < dst.length := h.lt_edges hvn hlt
    step as ⟨i3, hi3⟩
    step as ⟨_, back, hback⟩
    step as ⟨w, hw⟩
    have hw' : w.val = nth dst k.val := by rw [hw]
    have hwn : w.val < n := by rw [hw']; exact h.target _ hke
    subst hback
    -- the state after taking the edge
    have e0 : abs { s with cursor := s.cursor.set v i3 } =
        { abs s with cur := fun x => if x = (abs s).call ((abs s).nc - 1) then (abs s).cur x + 1 else (abs s).cur x } := by
      simp only [abs, Scc.St.mk.injEq, true_and, and_true]
      funext x
      rw [nth_set (by omega)]
      show _ = if x = nth s.call (s.nc.val - 1) then nth s.cursor x + 1 else nth s.cursor x
      by_cases e : x = v.val
      · rw [ite_eq_left e, ite_eq_left (by omega), e, hi3, hk']
      · rw [ite_eq_right e, ite_eq_right (by omega)]
    have hcur : (abs s).cur ((abs s).call ((abs s).nc - 1)) = k.val := by
      show nth s.cursor (nth s.call (s.nc.val - 1)) = k.val
      rw [← hv', hk']
    have hk0 : (abs s).cur ((abs s).call ((abs s).nc - 1)) < (gr h active).row ((abs s).call ((abs s).nc - 1) + 1) := by
      show nth s.cursor (nth s.call (s.nc.val - 1)) < nth row (nth s.call (s.nc.val - 1) + 1)
      rw [← hv', ← hk']; exact hlt
    have adv := inv.advance hc hk0
    have fl := fuel_advance (G := gr h active) (s := abs s) (u := (abs s).call ((abs s).nc - 1))
      (inv.call_ok _ (show s.nc.val - 1 < s.nc.val by omega)).1
      (inv.call_ok _ (show s.nc.val - 1 < s.nc.val by omega)).2.2 hk0
    rw [← e0] at adv fl
    rw [hcur] at adv
    have sz1 : Sized n { s with cursor := s.cursor.set v i3 } := ⟨s1, s2, s3, by simpa using s4, s5, s6, s7⟩
    -- the edge just taken
    have hedge : bit active w.val → (gr h active).Edge v.val w.val := by
      intro hact
      refine ⟨hvn, ?_, hact, k.val, by rw [hk']; exact c1, hlt, hw'.symm⟩
      have := inv.call_pend (show s.nc.val - 1 < s.nc.val by omega)
      have t3' := (inv.call_ok _ (show s.nc.val - 1 < s.nc.val by omega)).2.2
      have := (inv.pend_ok _ (show (abs s).pos ((abs s).call (s.nc.val - 1)) - 1 < (abs s).np by omega)).1
      rw [(inv.call_pend (show s.nc.val - 1 < s.nc.val by omega)).2] at this
      rw [hv']; exact this
    step as ⟨b, hb⟩
    split
    · have hact : bit active w.val := by rw [bit, ← hb]; assumption
      step as ⟨b1, hb1⟩
      split
      · have hdone : bit s.done w.val := by rw [bit, ← hb1]; assumption
        simp only [WP.spec_ok]
        exact ⟨sz1, adv.skip (fun _ => by show bit s.done (nth dst k.val); rw [← hw']; exact hdone),
          fun _ _ hx => hx, by omega⟩
      · step as ⟨p, hp⟩
        have hp' : p.val = nth s.pos w.val := by rw [hp]
        split
        · -- a new node
          have hp0 : nth s.pos w.val = 0 := by rw [← hp', Vec.us_eq.mp ‹p = 0#usize›]; rfl
          have hnp : s.np.val < n := inv.np_lt hwn hp0
          have hnb' : s.nb.val < n := lt_of_le_of_lt inv.nb_le hnp
          have hnc' : s.nc.val < n := lt_of_le_of_lt inv.nc_le hnp
          step with enter_spec (h := h) (active := active) { s with cursor := s.cursor.set v i3 } w sz1 hr hwn hnp hnb' hnc'
            as ⟨r, r1, r2⟩
          refine ⟨r1, ?_, ?_, ?_⟩
          · rw [r2]
            refine adv.enter_inv hwn hact hp0 (fun x hx => by rw [hx]; exact hw'.symm)
              (Or.inr ⟨hc, ?_⟩)
            show (gr h active).Edge (nth s.call (s.nc.val - 1)) w.val
            rw [← hv']; exact hedge hact
          · intro x hx hx0
            have : nth r.pos x = (abs r).pos x := rfl
            rw [this, r2]
            simp only [Scc.Inv.enter]
            split
            · omega
            · exact hx0
          · have := fuel_enter (G := gr h active) (s := abs { s with cursor := s.cursor.set v i3 }) hwn hp0
            rw [r2]; omega
        · -- an edge back into the pending nodes
          have hp0 : nth s.pos w.val ≠ 0 := by
            rw [← hp']; exact fun h => ‹¬ p = 0#usize› (Vec.us_eq.mpr h)
          have hnd : ¬ bit s.done w.val := by rw [bit, ← hb1]; assumption
          have hpw := (inv.pos_ok w.val hwn hp0).resolve_left hnd
          have hpw1 : nth s.pos w.val ≤ s.np.val := hpw.1
          have hpw2 : nth s.pend (nth s.pos w.val - 1) = w.val := hpw.2
          step as ⟨a, ha'⟩
          step with merge_spec { s with cursor := s.cursor.set v i3 } a sz1 adv hc
            (by show a.val < s.np.val; omega) (by
              show (gr h active).Reach (nth s.call (s.nc.val - 1)) (nth s.pend a.val)
              rw [← hv', ha', hp', hpw2]; exact (hedge hact).reach) as ⟨r, r1, r2, r3, r4⟩
          have hpos : nth r.pos = nth s.pos := congrArg Scc.St.pos r3
          have hnc : (abs r).nc = (abs s).nc := by rw [r3]; rfl
          refine ⟨r1, r2.merged (by rw [hnc]; exact hc) ?_ ?_, ?_, ?_⟩
          · show nth r.pos (nth dst k.val) ≠ 0
            rw [hpos, ← hw']; exact hp0
          · show nth r.bound (r.nb.val - 1) ≤ nth r.pos (nth dst k.val) - 1
            rw [hpos, ← hw']; omega
          · intro x _ hx0; rw [hpos]; exact hx0
          · have := fuel_congr (G := gr h active) (s := abs { s with cursor := s.cursor.set v i3 }) (r := abs r)
              (by rw [r3]) (by rw [r3])
            have e : (abs { s with cursor := s.cursor.set v i3 }).nc = (abs s).nc := rfl
            omega
    · have hact : ¬ bit active w.val := by rw [bit, ← hb]; assumption
      simp only [WP.spec_ok]
      exact ⟨sz1, adv.skip (fun hx => absurd (by rw [hw']; exact hx) hact), fun _ _ hx => hx, by omega⟩
  · have hfin : nth s.cursor v.val = nth row (v.val + 1) := by
      have : ¬ k.val < i2.val := fun h => ‹¬ k < i2› (Vec.us_lt.mpr h)
      omega
    step as ⟨i3, hi3⟩
    step as ⟨b, hb⟩
    have hb' : b.val = nth s.bound (s.nb.val - 1) := by rw [hb, hi3]
    have hbn : nth s.bound (s.nb.val - 1) < s.np.val := inv.bound_lt _ (show s.nb.val - 1 < s.nb.val by omega)
    step as ⟨p, hp⟩
    have hp' : p.val = nth s.pos v.val := by rw [hp]
    step as ⟨i5, hi5⟩
    split
    · have he : nth s.pos v.val = b.val + 1 := by rw [← hp', Vec.us_eq.mp ‹p = i5›, hi5]
      step with close_spec (h := h) (active := active) s b v sz inv hc (by rw [← hv']; exact hfin)
        (by rw [← hv']; exact he) hb' hv' { s with nc := i } rfl hi as ⟨r, r1, r2, r3, r4, r5⟩
      refine ⟨r1, r2, fun x _ hx0 => by rw [r3]; exact hx0, ?_⟩
      have := fuel_congr (G := gr h active) (s := abs s) (r := abs r)
        (by show nth r.pos = nth s.pos; rw [r3]) (by show nth r.cursor = nth s.cursor; rw [r4])
      have e1 : (abs r).nc = i.val := by show r.nc.val = i.val; rw [r5]
      have e2 : (abs s).nc = s.nc.val := rfl
      omega
    · have hne : nth s.pos v.val ≠ b.val + 1 := by
        rw [← hp', ← hi5]; exact fun h => ‹¬ p = i5› (Vec.us_eq.mpr h)
      simp only [WP.spec_ok]
      have := inv.leave hc
        (by show nth s.cursor (nth s.call (s.nc.val - 1)) = nth row (nth s.call (s.nc.val - 1) + 1)
            rw [← hv']; exact hfin)
        (by show nth s.pos (nth s.call (s.nc.val - 1)) ≠ nth s.bound (s.nb.val - 1) + 1
            rw [← hv', ← hb']; exact hne)
      have e : ({ abs s with nc := (abs s).nc - 1 } : Scc.St) = abs { s with nc := i } := by
        simp only [abs, hi]
      rw [e] at this
      refine ⟨⟨s1, s2, s3, s4, s5, s6, s7⟩, this, fun _ _ hx => hx, ?_⟩
      have := fuel_congr (G := gr h active) (s := abs s) (r := abs { s with nc := i }) rfl rfl
      have e1 : (abs { s with nc := i }).nc = i.val := rfl
      have e2 : (abs s).nc = s.nc.val := rfl
      omega

/-! ### The whole search -/

theorem poll_spec {P : Type _} {inst : Poll P} (ans : Answers inst) (p : P) :
    inst.poll p ⦃ _ _ => True ⦄ := by
  obtain ⟨⟨a, b⟩, h⟩ := ans p
  rw [h]; simp

theorem walk_loop_spec {P : Type _} {inst : Poll P} (ans : Answers inst) (s : Search) (poll : P)
    (sz : Sized n s) (ha : active.length = n)
    (inv : Scc.Inv (gr h active) (fun _ => False) (abs s)) :
    walk_loop inst row dst active s poll ⦃ b c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 _ => b = true →
      Sized n ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ ∧
      Scc.Inv (gr h active) (fun _ => False) (abs ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩) ∧
      c10.val = 0 ∧ ∀ v < n, nth s.pos v ≠ 0 → nth c1 v ≠ 0 ⦄ := by
  unfold walk_loop
  split
  · step with poll_spec ans poll as ⟨b, poll1⟩
    split
    · step with advance_spec s sz ha inv (by scalar_tac) as ⟨r, hr⟩
      obtain ⟨r1, r2, r3, r4⟩ := hr
      step with walk_loop_spec ans r poll1 r1 ha r2 as
        ⟨b', c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, p', hh⟩
      obtain ⟨h1, h2, h3, h4⟩ := hh (by assumption)
      exact ⟨h1, h2, h3, fun v hv hx => h4 v hv (r3 v hv hx)⟩
    · simp [WP.uncurry']
  · simp only [WP.spec_ok, WP.uncurry']
    intro _
    exact ⟨sz, inv, by scalar_tac, fun _ _ hx => hx⟩
termination_by fuel (gr h active) (abs s)
decreasing_by exact r4

@[step]
theorem walk_spec {P : Type _} {inst : Poll P} (ans : Answers inst) (s : Search) (poll : P)
    (sz : Sized n s) (ha : active.length = n)
    (inv : Scc.Inv (gr h active) (fun _ => False) (abs s)) :
    walk inst row dst active s poll ⦃ b r _ => b = true → Sized n r ∧
      Scc.Inv (gr h active) (fun _ => False) (abs r) ∧ r.nc.val = 0 ∧
      ∀ v < n, nth s.pos v ≠ 0 → nth r.pos v ≠ 0 ⦄ := by
  unfold walk
  step with walk_loop_spec ans s poll sz ha inv as ⟨b, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, p', hh⟩
  exact hh

/-- Labels that identify the components of the active subgraph. -/
structure Labels (h : RowsOk row dst n) (active : alloc.vec.Vec Bool) (label : alloc.vec.Vec Usize) : Prop where
  length : label.length = n
  member : ∀ u < n, bit active u → nth label u < n ∧ bit active (nth label u) ∧
    (gr h active).Reach u (nth label u) ∧ (gr h active).Reach (nth label u) u
  iff : ∀ u < n, ∀ w < n, bit active u → bit active w →
    (nth label u = nth label w ↔ (gr h active).Reach u w ∧ (gr h active).Reach w u)

theorem components_loop_spec {P : Type _} {inst : Poll P} (ans : Answers inst) (poll : P)
    (m : Usize) (s : Search) (v : Usize) (sz : Sized n s) (ha : active.length = n) (hm : m.val = n)
    (inv : Scc.Inv (gr h active) (fun _ => False) (abs s)) (hc : s.nc.val = 0) (hv : v.val ≤ n)
    (seen : ∀ u < v.val, bit active u → nth s.pos u ≠ 0) :
    components_loop inst row dst active poll m s v ⦃ o _ => ∀ label, o = some label →
      Labels h active label ⦄ := by
  have hidle : s.np.val = 0 := inv.idle hc
  have hall : ∀ u < n, nth s.pos u ≠ 0 → bit s.done u := by
    intro u hu hp
    refine (inv.pos_ok u hu hp).resolve_right (fun hh => ?_)
    have h1 : nth s.pos u ≤ s.np.val := hh.1
    omega
  unfold components_loop
  split
  · have hvn : v.val < n := by scalar_tac
    step as ⟨b, hb⟩
    split
    · have hact : bit active v.val := by rw [bit, ← hb]; assumption
      have h2 := sz.done
      step as ⟨b1, hb1⟩
      split
      · have hd : bit s.done v.val := by rw [bit, ← hb1]; assumption
        step as ⟨v1, hv1⟩
        refine components_loop_spec ans poll m s v1 sz ha hm inv hc (by omega) (fun u hu hx => ?_)
        rcases Nat.lt_or_ge u v.val with hlt | hge
        · exact seen u hlt hx
        · have : u = v.val := by omega
          subst this; exact (inv.done_ok _ hvn hd).2
      · have hd : ¬ bit s.done v.val := by rw [bit, ← hb1]; assumption
        have hp0 : nth s.pos v.val = 0 := by
          by_contra hne; exact hd (hall _ hvn hne)
        have hnb : s.nb.val ≤ s.np.val := inv.nb_le
        step with enter_spec (h := h) (active := active) s v sz h.length hvn (by omega) (by omega) (by omega)
          as ⟨r, r1, r2⟩
        have ri := inv.enter_inv hvn hact hp0 (fun k hk => hk.elim) (Or.inl hidle)
        have rp : ∀ x, nth r.pos x = if x = v.val then s.np.val + 1 else nth s.pos x := by
          intro x
          have : nth r.pos x = (abs r).pos x := rfl
          rw [this, r2]; rfl
        rw [← r2] at ri
        step with walk_spec ans r poll r1 ha ri as ⟨ok, t, p', ht⟩
        split
        · obtain ⟨t1, t2, t3, t4⟩ := ht (by assumption)
          step as ⟨v1, hv1⟩
          refine components_loop_spec ans p' m t v1 t1 ha hm t2 t3 (by omega) (fun u hu hx => ?_)
          refine t4 u (by omega) ?_
          rw [rp]
          split
          · omega
          · exact seen u (by omega) hx
        · simp [WP.uncurry']
    · have hact : ¬ bit active v.val := by rw [bit, ← hb]; assumption
      step as ⟨v1, hv1⟩
      refine components_loop_spec ans poll m s v1 sz ha hm inv hc (by omega) (fun u hu hx => ?_)
      rcases Nat.lt_or_ge u v.val with hlt | hge
      · exact seen u hlt hx
      · have : u = v.val := by omega
        subst this; exact absurd hx hact
  · have hvn : v.val = n := by scalar_tac
    simp only [WP.spec_ok, WP.uncurry', Option.some.injEq]
    rintro _ rfl
    have hd : ∀ u < n, bit active u → bit s.done u := fun u hu hx => hall u hu (seen u (by omega) hx)
    refine ⟨sz.label, fun u hu hx => ?_, fun u hu w hw hx hy => ⟨fun e => ?_, fun ⟨r1, r2⟩ => ?_⟩⟩
    · obtain ⟨l1, l2, l3⟩ := inv.label_ok u hu (hd u hu hx)
      exact ⟨l1, (inv.done_ok _ l1 l2).1, l3⟩
    · obtain ⟨_, _, l3, l4⟩ := inv.label_ok u hu (hd u hu hx)
      obtain ⟨_, _, l5, l6⟩ := inv.label_ok w hw (hd w hw hy)
      have e' : (abs s).label u = (abs s).label w := e
      rw [e'] at l3 l4
      exact ⟨l3.trans l6, l5.trans l4⟩
    · exact inv.label_eq u w hu hw (hd u hu hx) (hd w hw hy) r1 r2
termination_by n - v.val
decreasing_by all_goals have : (1#usize).val = 1 := rfl; omega

/-- **The component search is correct.** Whenever it finishes, two active nodes
have equal labels iff each reaches the other through active nodes. -/
@[step]
theorem components_spec {P : Type _} {inst : Poll P} (ans : Answers inst) (h : RowsOk row dst n)
    (poll : P) (ha : active.length = n) :
    components inst row dst active poll ⦃ o _ => ∀ label, o = some label → Labels h active label ⦄ := by
  unfold components
  simp only []
  step as ⟨z, hz, hzl⟩
  step as ⟨f, hf, hfl⟩
  have zero : ∀ x, nth z x = 0 := by
    intro x; rw [nth, hz, Vec.getElem!_replicate]; split <;> rfl
  have no : ∀ x, ¬ bit f x := by
    intro x; rw [bit, hf, Vec.getElem!_replicate]; split <;> simp
  have hzl' : z.length = n := by rw [hzl]; exact ha
  have hfl' : f.length = n := by rw [hfl]; exact ha
  refine components_loop_spec ans poll active.len _ 0#usize ⟨hzl', hfl', hzl', hzl', hzl', hzl', hzl'⟩
    ha ha ?_ rfl (by simp) (fun u hu => by simp at hu)
  constructor <;> simp only [abs]
  · intro i hi; simp at hi
  · intro v _ hx; exact absurd (zero v) hx
  · intro v _ hx; exact absurd hx (no v)
  · intro i hi; simp at hi
  · intro i j _ hj; simp at hj
  · intro hi; simp at hi
  · intro i hi; simp at hi
  · intro i j _ hj; simp at hj
  · intro i hi; simp at hi
  · intro v _ hx; exact absurd (zero v) hx
  · intro i hi; simp at hi
  · intro i hi; simp at hi
  · intro u w hx; exact absurd hx (no u)
  · intro i j _ hj; simp at hj
  · intro i j _ hj; simp at hj
  · intro u _ hx; exact absurd hx (no u)
  · intro u w _ _ hx; exact absurd hx (no u)

end
end kernel.kernel
