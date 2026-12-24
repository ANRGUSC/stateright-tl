import Proofs.Valid
/-! Numbering of pairs and strings. A number always stands for what it was
given for, and numbers in use never change their meaning. -/
open Aeneas Aeneas.Std Result Spec

attribute [-simp] List.getElem!_eq_getElem?_getD

namespace kernel.kernel

/-- `w` extends `v`. -/
def Ext {α : Type _} (v w : alloc.vec.Vec α) : Prop := ∃ l, w.val = v.val ++ l

namespace Ext
variable {α : Type _} {u v w : alloc.vec.Vec α}
theorem refl (v : alloc.vec.Vec α) : Ext v v := ⟨[], by simp⟩
theorem trans (h1 : Ext u v) (h2 : Ext v w) : Ext u w := by
  obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
  exact ⟨a ++ b, by rw [hb, ha, List.append_assoc]⟩
theorem push {x : α} (h : w.val = v.val ++ [x]) : Ext v w := ⟨[x], h⟩
theorem le (h : Ext v w) : v.length ≤ w.length := by
  obtain ⟨l, hl⟩ := h
  have := congrArg List.length hl
  rw [List.length_append] at this
  show v.val.length ≤ w.val.length; omega
theorem get [Inhabited α] (h : Ext v w) {i : ℕ} (hi : i < v.length) : w.val[i]! = v.val[i]! := by
  obtain ⟨l, hl⟩ := h
  rw [hl]; simp only [List.getElem!_eq_getElem?_getD]
  rw [List.getElem?_append_left hi]
end Ext

theorem Ext.nth {v w : alloc.vec.Vec Usize} (h : Ext v w) {i : ℕ} (hi : i < v.length) :
    nth w i = nth v i := by simp only [Spec.nth, h.get hi]

/-- Entry of a string of codes. -/
abbrev dig (v : alloc.vec.Vec U8) (i : ℕ) : ℕ := (v.val[i]!).val

theorem get_push {α : Type _} [Inhabited α] {v w : alloc.vec.Vec α} {x : α} (h : w.val = v.val ++ [x]) (i : ℕ) :
    w.val[i]! = if i < v.length then v.val[i]! else if i = v.length then x else default := by
  rw [h, Vec.getElem!_push]

theorem nth_push {v w : alloc.vec.Vec Usize} {x : Usize} (h : w.val = v.val ++ [x]) (i : ℕ) :
    nth w i = if i < v.length then nth v i else if i = v.length then x.val else 0 := by
  simp only [nth, get_push h]
  split_ifs <;> rfl

theorem nth_set' {v : alloc.vec.Vec Usize} {i x : Usize} {j : ℕ} (h : i.val < v.length) :
    nth (v.set i x) j = if j = i.val then x.val else nth v j := by
  simp only [nth, alloc.vec.Vec.set_val_eq, Vec.getElem!_set]
  by_cases e : j = i.val
  · subst e; rw [ite_eq_left ⟨rfl, h⟩, ite_eq_left rfl]
  · rw [ite_eq_right (by omega), ite_eq_right e]

theorem vset_len {α : Type _} (v : alloc.vec.Vec α) (i : Usize) (x : α) :
    (v.set i x).length = v.length := by simp

/-- `omega` that sees through table entries. -/
macro "nomega" : tactic =>
  `(tactic| ((try simp only [Spec.nth, dig, vset_len, Vec.uv_eq] at *); omega))

/-! ### Pairs -/

structure PairsOk (p : Pairs) : Prop where
  right : p.right.length = p.left.length
  link : p.link.length = p.left.length
  buckets : 0 < p.head.length
  head_le : ∀ h < p.head.length, nth p.head h ≤ p.left.length
  link_le : ∀ i < p.left.length, nth p.link i ≤ i

@[step]
theorem new_pairs_spec (size : Usize) (h : 0 < size.val) :
    new_pairs size ⦃ p => PairsOk p ∧ p.left.length = 0 ∧ p.right.length = 0 ⦄ := by
  unfold new_pairs
  step as ⟨v, h1, h2⟩
  refine ⟨⟨rfl, rfl, by rw [h2]; exact h, fun i _ => ?_, fun i hi => ?_⟩, rfl, rfl⟩
  · rw [nth, h1, Vec.getElem!_replicate]; split <;> exact Nat.zero_le _
  · exact absurd hi (Nat.not_lt_zero _)

@[step]
theorem bucket_spec (p : Pairs) (a b : Usize) (ok : PairsOk p) :
    bucket p a b ⦃ h => h.val < p.head.length ⦄ := by
  have hb := ok.buckets
  have hb' : p.head.len.val ≠ 0 := by
    have : p.head.len.val = p.head.length := by simp
    omega
  unfold bucket
  simp only [lift]
  step as ⟨r, hr⟩
  rw [hr]
  exact Nat.mod_lt _ (by simpa using hb)

theorem find_pair_loop_spec (l r k : alloc.vec.Vec Usize) (a b i : Usize)
    (h1 : r.length = l.length) (h2 : k.length = l.length) (h3 : ∀ i < l.length, nth k i ≤ i)
    (hi : i.val ≤ l.length) :
    find_pair_loop l r k a b i ⦃ x => x.val ≤ l.length ∧
      (x.val < l.length → nth l x.val = a.val ∧ nth r x.val = b.val) ⦄ := by
  unfold find_pair_loop
  split
  · have hne : i.val ≠ 0 := by scalar_tac
    step as ⟨j, hj⟩
    step as ⟨x, hx⟩
    split
    · step as ⟨y, hy⟩
      split
      · simp only [WP.spec_ok]
        exact ⟨by omega, fun _ => ⟨by rw [nth, ← hx, ‹x = a›], by rw [nth, ← hy, ‹y = b›]⟩⟩
      · step as ⟨z, hz⟩
        have := h3 j.val (by omega)
        exact find_pair_loop_spec l r k a b z h1 h2 h3 (by nomega)
    · step as ⟨z, hz⟩
      have := h3 j.val (by omega)
      exact find_pair_loop_spec l r k a b z h1 h2 h3 (by nomega)
  · simp only [WP.spec_ok]
    have : l.len.val = l.length := by simp
    exact ⟨by omega, fun h => by omega⟩
termination_by i.val
decreasing_by all_goals (have : (1#usize).val = 1 := rfl); nomega

@[step]
theorem find_pair_spec (p : Pairs) (a b : Usize) (ok : PairsOk p) :
    find_pair p a b ⦃ x => x.val ≤ p.left.length ∧
      (x.val < p.left.length → nth p.left x.val = a.val ∧ nth p.right x.val = b.val) ⦄ := by
  unfold find_pair
  step as ⟨h, hh⟩
  step as ⟨i, hi⟩
  exact find_pair_loop_spec _ _ _ a b i ok.right ok.link ok.link_le (by rw [hi]; exact ok.head_le _ hh)

theorem spread_loop_spec (l r d k : alloc.vec.Vec Usize) (i : Usize)
    (hr : r.length = l.length) (hk : k.length = l.length) (hd : 0 < d.length) (hi : i.val ≤ l.length)
    (hdl : ∀ h < d.length, nth d h ≤ i.val) (hkl : ∀ j < l.length, nth k j ≤ j) :
    spread_loop l r d k i ⦃ d' k' => PairsOk ⟨l, r, d', k'⟩ ⦄ := by
  unfold spread_loop
  simp only []
  split
  · have hlt : i.val < l.length := by scalar_tac
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    step with bucket_spec ⟨l, r, d, k⟩ x y
      ⟨hr, hk, hd, fun h hh => le_trans (hdl h hh) hi, hkl⟩ as ⟨h, hh⟩
    have hh' : h.val < d.length := hh
    step as ⟨first, hf⟩
    step as ⟨_, back, hb⟩
    step as ⟨n, hn⟩
    step as ⟨_, back1, hb1⟩
    subst hb hb1
    have h0 : nth d h.val ≤ i.val := hdl _ hh'
    refine spread_loop_spec l r (d.set h n) (k.set i first) n hr (by rw [vset_len]; exact hk)
      (by rw [vset_len]; exact hd) (by omega) (fun g hg => ?_) (fun j hj => ?_)
    · rw [vset_len] at hg
      rw [nth_set' hh']
      split
      · exact le_rfl
      · have := hdl g hg; omega
    · rw [nth_set' (by omega)]
      split
      · nomega
      · exact hkl j hj
  · simp only [WP.spec_ok, WP.uncurry']
    exact ⟨hr, hk, hd, fun h hh => le_trans (hdl h hh) hi, hkl⟩
termination_by l.length - i.val
decreasing_by all_goals scalar_tac

theorem spread_spec (p : Pairs) (ok : PairsOk p) (hl : p.left.length < 1000000000) :
    spread p ⦃ r => PairsOk r ∧ r.left = p.left ∧ r.right = p.right ⦄ := by
  unfold spread
  simp only []
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨v, v1, v2⟩
  step with spread_loop_spec p.left p.right v p.link 0#usize ok.right ok.link (by omega) (by simp)
    (fun h _ => by rw [nth, v1, Vec.getElem!_replicate]; split <;> exact Nat.zero_le _) ok.link_le
    as ⟨d, k, hdk⟩
  exact hdk

@[step]
theorem add_pair_spec (p : Pairs) (a b : Usize) (ok : PairsOk p) (hl : p.left.length < 4000000000) :
    add_pair p a b ⦃ r => PairsOk r ∧ r.left.val = p.left.val ++ [a] ∧ r.right.val = p.right.val ++ [b] ⦄ := by
  have grow : (if p.left.len ≥ p.head.len then
        (let i2 := p.left.len; if i2 < TABLE then spread p else Result.ok p) else Result.ok p)
      ⦃ q => PairsOk q ∧ q.left = p.left ∧ q.right = p.right ⦄ := by
    split
    · simp only []
      split
      · exact spread_spec p ok (by scalar_tac)
      · simpa using ok
    · simpa using ok
  unfold add_pair
  simp only [] at grow ⊢
  step with grow as ⟨q, hq, hleft, hright⟩
  rw [← hleft, ← hright]
  rw [← hleft] at hl
  clear grow hleft hright ok
  have ok := hq
  have e1 := ok.right
  have e2 := ok.link
  step as ⟨h, hh⟩
  step as ⟨first, hf⟩
  step as ⟨l, l1, l2⟩
  step as ⟨r, r1, r2⟩
  step as ⟨k, k1, k2⟩
  step as ⟨_, back, hb⟩
  subst hb
  refine ⟨⟨by nomega, by nomega, by rw [vset_len]; exact ok.buckets, fun x hx => ?_, fun i hi => ?_⟩, l1, r1⟩
  · rw [vset_len] at hx
    simp only []
    rw [nth_set' hh]
    split
    · simp
    · have := ok.head_le x hx; omega
  · simp only [] at hi ⊢
    rw [nth_push k1]
    split
    · exact ok.link_le i (by omega)
    · split
      · have := ok.head_le h.val hh; nomega
      · omega

/-! ### Strings -/

@[step]
theorem same_loop_spec (a b : alloc.vec.Vec U8) (i : Usize) (hl : a.length = b.length)
    (h : ∀ j < i.val, a.val[j]! = b.val[j]!) :
    same_loop a b i ⦃ r => r = true → a = b ⦄ := by
  unfold same_loop
  simp only []
  split
  · step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    split
    · simp
    · have hxy : x = y := by
        have := ‹¬ (x != y) = true›
        by_contra hne; exact this (by simp only [bne_iff_ne]; exact hne)
      step as ⟨j, hj⟩
      refine same_loop_spec a b j hl (fun k hk => ?_)
      rcases Nat.lt_or_ge k i.val with hlt | hge
      · exact h k hlt
      · have : k = i.val := by omega
        subst this; rw [← hx, ← hy, hxy]
  · simp only [WP.spec_ok, forall_const]
    have hi : a.length ≤ i.val := by scalar_tac
    apply alloc.vec.Vec.ext
    apply List.ext_getElem hl
    intro j h1 h2
    have := h j (lt_of_lt_of_le h1 hi)
    rwa [getElem!_pos a.val j h1, getElem!_pos b.val j h2] at this
termination_by a.length - i.val
decreasing_by scalar_decr_tac

@[step]
theorem same_spec (a b : alloc.vec.Vec U8) : same a b ⦃ r => r = true → a = b ⦄ := by
  unfold same
  simp only []
  split
  · simp
  · exact same_loop_spec a b 0#usize (by scalar_tac) (fun j hj => by simp at hj)

/-- The search tree has valid pointers. Its shape does not matter for correctness. -/
structure PoolOk (p : Pool) : Prop where
  nonempty : 0 < p.zero.length
  one : p.one.length = p.zero.length
  two : p.two.length = p.zero.length
  item : p.item.length = p.zero.length
  zero_lt : ∀ i < p.zero.length, nth p.zero i < p.zero.length
  one_lt : ∀ i < p.zero.length, nth p.one i < p.zero.length
  two_lt : ∀ i < p.zero.length, nth p.two i < p.zero.length
  item_le : ∀ i < p.zero.length, nth p.item i ≤ p.items.length

theorem sprout_spec (p : Pool) (h1 : p.one.length = p.zero.length) (h2 : p.two.length = p.zero.length)
    (h3 : p.item.length = p.zero.length)
    (z0 : ∀ i < p.zero.length, nth p.zero i < p.zero.length)
    (z1 : ∀ i < p.zero.length, nth p.one i < p.zero.length)
    (z2 : ∀ i < p.zero.length, nth p.two i < p.zero.length)
    (z3 : ∀ i < p.zero.length, nth p.item i ≤ p.items.length)
    (hl : p.zero.length < 4000000000) :
    sprout p ⦃ r => PoolOk r ∧ r.items = p.items ∧ r.zero.length = p.zero.length + 1 ⦄ := by
  unfold sprout
  step as ⟨a, a1, a2⟩
  step as ⟨b, b1, b2⟩
  step as ⟨c, c1, c2⟩
  step as ⟨d, d1, d2⟩
  refine ⟨⟨by simp only []; omega, by simp only []; omega, by simp only []; omega, by simp only []; omega,
    ?_, ?_, ?_, ?_⟩, a2⟩ <;> intro i hi <;> simp only [] at hi ⊢
  · rw [nth_push a1]; split
    · have := z0 i (by assumption); omega
    · split
      · show 0 < _; omega
      · omega
  · rw [nth_push b1]; split
    · have := z1 i (by omega); omega
    · split
      · show 0 < _; omega
      · omega
  · rw [nth_push c1]; split
    · have := z2 i (by omega); omega
    · split
      · show 0 < _; omega
      · omega
  · rw [nth_push d1]; split
    · exact z3 i (by omega)
    · split <;> exact Nat.zero_le _

@[step]
theorem new_pool_spec : new_pool ⦃ p => PoolOk p ∧ p.items.length = 0 ⦄ := by
  unfold new_pool
  step with sprout_spec
    ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩
    rfl rfl rfl (fun i hi => absurd hi (Nat.not_lt_zero _))
    (fun i hi => absurd hi (Nat.not_lt_zero _)) (fun i hi => absurd hi (Nat.not_lt_zero _))
    (fun i hi => absurd hi (Nat.not_lt_zero _)) (by show 0 < 4000000000; omega) as ⟨p, h1, h2, h3⟩
  exact ⟨h1, by rw [h2]; rfl⟩

theorem PoolOk.set_zero {p : Pool} (ok : PoolOk p) (at' x : Usize) (h : at'.val < p.zero.length)
    (hx : x.val < p.zero.length) : PoolOk { p with zero := p.zero.set at' x } := by
  obtain ⟨h0, h1, h2, h3, z0, z1, z2, z3⟩ := ok
  constructor <;> simp only [vset_len] <;> try assumption
  intro i hi; rw [nth_set' h]; split
  · exact hx
  · exact z0 i hi

theorem PoolOk.set_one {p : Pool} (ok : PoolOk p) (at' x : Usize) (h : at'.val < p.zero.length)
    (hx : x.val < p.zero.length) : PoolOk { p with one := p.one.set at' x } := by
  obtain ⟨h0, h1, h2, h3, z0, z1, z2, z3⟩ := ok
  constructor <;> simp only [vset_len] <;> try assumption
  intro i hi; rw [nth_set' (by omega)]; split
  · exact hx
  · exact z1 i hi

theorem PoolOk.set_two {p : Pool} (ok : PoolOk p) (at' x : Usize) (h : at'.val < p.zero.length)
    (hx : x.val < p.zero.length) : PoolOk { p with two := p.two.set at' x } := by
  obtain ⟨h0, h1, h2, h3, z0, z1, z2, z3⟩ := ok
  constructor <;> simp only [vset_len] <;> try assumption
  intro i hi; rw [nth_set' (by omega)]; split
  · exact hx
  · exact z2 i hi

@[step]
theorem child_spec (p : Pool) (at' : Usize) (digit : U8) (ok : PoolOk p) (h : at'.val < p.zero.length)
    (hl : p.zero.length < 4000000000) :
    child p at' digit ⦃ r q => PoolOk q ∧ r.val < q.zero.length ∧ q.items = p.items ⦄ := by
  have key : (if digit = 0#u8 then do
        let old1 ← p.zero.index_usize at'
        Result.ok (p.items, p.zero, p.one, p.two, p.item, old1)
      else do
        let i ← if digit = 1#u8 then p.one.index_usize at' else p.two.index_usize at'
        Result.ok (p.items, p.zero, p.one, p.two, p.item, i)) ⦃ a b c d e f =>
      a = p.items ∧ b = p.zero ∧ c = p.one ∧ d = p.two ∧ e = p.item ∧ f.val < p.zero.length ⦄ := by
    have h1 := ok.one
    have h2 := ok.two
    split
    · step as ⟨x, hx⟩
      rw [hx]; exact ok.zero_lt _ h
    · split
      · step as ⟨x, hx⟩
        rw [hx]; exact ok.one_lt _ h
      · step as ⟨x, hx⟩
        rw [hx]; exact ok.two_lt _ h
  unfold child
  simp only [alloc.vec.Vec.index_slice_index]
  step with key as ⟨a, b, c, d, e, f, e1, e2, e3, e4, e5, hf⟩
  subst e1 e2 e3 e4 e5
  split
  · simp only [WP.spec_ok, WP.uncurry']; exact ⟨ok, hf, trivial⟩
  · step with sprout_spec p ok.one ok.two ok.item ok.zero_lt ok.one_lt ok.two_lt ok.item_le hl
      as ⟨q, q1, q2, q3⟩
    have hn : p.zero.len.val < q.zero.length := by simp [q3]
    have ha : at'.val < q.zero.length := by omega
    have o1 := q1.one
    have o2 := q1.two
    split
    · step as ⟨_, back, hb⟩
      subst hb
      exact ⟨q1.set_zero _ _ ha hn, by rw [vset_len]; exact hn, q2⟩
    · split
      · step as ⟨_, back, hb⟩
        subst hb
        exact ⟨q1.set_one _ _ ha hn, hn, q2⟩
      · step as ⟨_, back, hb⟩
        subst hb
        exact ⟨q1.set_two _ _ ha hn, hn, q2⟩

/-- `q` has the strings of `p` and at most `key` besides, and `i` is the number of `key`. -/
def Numbered (p : Pool) (key : alloc.vec.Vec U8) (o : Option Usize) (q : Pool) : Prop :=
  PoolOk q ∧ (q.items = p.items ∨ q.items.val = p.items.val ++ [key]) ∧
  ∀ i, o = some i → i.val < q.items.length ∧ q.items.val[i.val]! = key

theorem Numbered.ext {p q : Pool} {key : alloc.vec.Vec U8} {o : Option Usize} (h : Numbered p key o q) :
    Ext p.items q.items := by
  rcases h.2.1 with e | e
  · rw [e]; exact Ext.refl _
  · exact Ext.push e

/-- Whatever holds of the old strings and of the key holds of all. -/
theorem Numbered.all {p q : Pool} {key : alloc.vec.Vec U8} {o : Option Usize} (h : Numbered p key o q)
    {Q : alloc.vec.Vec U8 → Prop} (h1 : ∀ i < p.items.length, Q p.items.val[i]!) (h2 : Q key) :
    ∀ i < q.items.length, Q q.items.val[i]! := by
  intro i hi
  rcases h.2.1 with e | e
  · rw [e] at hi ⊢; exact h1 i hi
  · have hl : q.items.length = p.items.length + 1 := by
      have := congrArg List.length e; simpa using this
    rw [get_push e]
    split
    · exact h1 i (by assumption)
    · rw [ite_eq_left (by omega)]; exact h2

theorem number_loop_spec (p : Pool) (key : alloc.vec.Vec U8) (at' i : Usize) (ok : PoolOk p)
    (h : at'.val < p.zero.length) :
    number_loop p key at' i ⦃ o a b c d e => Numbered p key o ⟨a, b, c, d, e⟩ ⦄ := by
  have fresh : ∀ (hc : ¬ p.items.len ≥ CAP), (do
      let v ← p.items.push key
      let i3 := v.len
      let (_, back) ← p.item.index_mut_usize at'
      let i4 := v.len
      let i5 ← i4 - 1#usize
      let v1 := back i3
      Result.ok (some i5, v, p.zero, p.one, p.two, v1)) ⦃ o a b c d e => Numbered p key o ⟨a, b, c, d, e⟩ ⦄ := by
    intro hc
    have hcl : p.items.length < 4000000000 := by scalar_tac
    have h3 := ok.item
    step as ⟨v, v1, v2⟩
    step as ⟨_, back, hb⟩
    have hv : v.len.val = p.items.length + 1 := by simpa using v2
    step as ⟨j, hj⟩
    subst hb
    refine ⟨?_, Or.inr v1, ?_⟩
    · obtain ⟨h0, h1, h2, h3, z0, z1, z2, z3⟩ := ok
      constructor <;> simp only [vset_len] <;> try assumption
      intro k hk; rw [nth_set' (by omega)]; split
      · omega
      · have := z3 k hk; omega
    · intro k hk
      simp only [Option.some.injEq] at hk
      subst hk
      have hjv : j.val = p.items.length := by omega
      refine ⟨by simp only []; omega, ?_⟩
      simp only []
      rw [get_push v1, ite_eq_right (by omega), ite_eq_left hjv]
  have none_ : ∀ q : Pool, PoolOk q → q.items = p.items → Numbered p key none q := by
    intro q hq e; exact ⟨hq, Or.inl e, by simp⟩
  unfold number_loop
  simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
  split
  · split
    · simp only [WP.spec_ok, WP.uncurry']; exact none_ p ok rfl
    · step as ⟨x, hx⟩
      step as ⟨r, q, q1, q2, q3⟩
      step as ⟨j, hj⟩
      refine WP.spec_mono (number_loop_spec q key r j q1 q2) ?_
      rintro ⟨o, a, b, c, d, e⟩ ⟨h1, h2, h3⟩
      exact ⟨h1, by rw [← q3]; exact h2, h3⟩
  · have h3 := ok.item
    step as ⟨found, hf⟩
    split
    · have hf0 : found.val ≠ 0 := by scalar_tac
      have := ok.item_le _ h
      have hfl : found.val ≤ p.items.length := by rw [hf]; exact this
      step as ⟨j, hj⟩
      step as ⟨v, hv⟩
      step as ⟨b, hb⟩
      split
      · simp only [WP.spec_ok, WP.uncurry']
        refine ⟨ok, Or.inl rfl, fun k hk => ?_⟩
        simp only [Option.some.injEq] at hk
        subst hk
        exact ⟨by simp only []; omega, by simp only []; rw [← hv]; exact hb (by assumption)⟩
      · split
        · simp only [WP.spec_ok, WP.uncurry']; exact none_ p ok rfl
        · exact fresh (by assumption)
    · split
      · simp only [WP.spec_ok, WP.uncurry']; exact none_ p ok rfl
      · exact fresh (by assumption)
termination_by key.length - i.val
decreasing_by scalar_decr_tac

@[step]
theorem number_spec (p : Pool) (key : alloc.vec.Vec U8) (ok : PoolOk p) :
    number p key ⦃ o q => Numbered p key o q ⦄ := by
  unfold number
  step with number_loop_spec p key 0#usize 0#usize ok (by simpa using ok.nonempty) as ⟨o, a, b, c, d, e, h⟩
  exact h

end kernel.kernel
