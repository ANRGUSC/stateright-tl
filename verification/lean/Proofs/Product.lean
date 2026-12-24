import Proofs.Letters
import Proofs.Search
/-!
The explored product is closed: from every node, every graph edge and every leaf
of the case for its letter lead to a node with the right state and requirements.
-/
open Aeneas Aeneas.Std Result Spec

attribute [-simp] List.getElem!_eq_getElem?_getD

namespace kernel.kernel

/-- State and requirement set of a product node. -/
abbrev stateOf (p : Product) (u : ℕ) : ℕ := nth p.pairs.left u
abbrev setOf (p : Product) (u : ℕ) : ℕ := nth p.pairs.right u
abbrev size (p : Product) : ℕ := p.pairs.left.length

/-- Tables of the product fit together. -/
structure ProdOk (g : Graph) (t : Tableau) (p : Product) : Prop where
  pairs : PairsOk p.pairs
  via : p.via.length = size p
  parent : p.parent.length = size p
  small : size p ≤ 4000000000
  edges : p.dst.length ≤ 4000000000
  edge : p.edge.length = p.dst.length
  leaf : p.leaf.length = p.dst.length
  state_lt : ∀ u < size p, stateOf p u < states g
  set_lt : ∀ u < size p, setOf p u < t.sets.items.length
  dst_lt : ∀ k < p.dst.length, nth p.dst k < size p
  edge_lt : ∀ k < p.dst.length, nth p.edge k < g.dst.length
  leaf_lt : ∀ k < p.dst.length, nth p.leaf k < t.leaves.length

/-- Everything in `p` keeps its number in `q`. -/
structure Larger (p q : Product) : Prop where
  left : Ext p.pairs.left q.pairs.left
  right : Ext p.pairs.right q.pairs.right
  dst : Ext p.dst q.dst
  edge : Ext p.edge q.edge
  leaf : Ext p.leaf q.leaf

theorem Larger.refl (p : Product) : Larger p p :=
  ⟨Ext.refl _, Ext.refl _, Ext.refl _, Ext.refl _, Ext.refl _⟩
theorem Larger.trans {p q r : Product} (h1 : Larger p q) (h2 : Larger q r) : Larger p r :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2, h1.3.trans h2.3, h1.4.trans h2.4, h1.5.trans h2.5⟩

theorem ProdOk.grow {g : Graph} {t t' : Tableau} {p : Product} (h : ProdOk g t p) (e : Grows t t') :
    ProdOk g t' p :=
  { h with
    set_lt := fun u hu => lt_of_lt_of_le (h.set_lt u hu) e.sets.le
    leaf_lt := fun k hk => lt_of_lt_of_le (h.leaf_lt k hk) e.leaves.le }

/-- Product edge `x` stands for graph edge `e` and leaf `k`. -/
def Stands (g : Graph) (t : Tableau) (p : Product) (e k x : ℕ) : Prop :=
  x < p.dst.length ∧ nth p.edge x = e ∧ nth p.leaf x = k ∧ stateOf p (nth p.dst x) = nth g.dst e ∧
  setOf p (nth p.dst x) = (t.leaves.val[k]!).next.val

theorem Stands.mono {g : Graph} {t t' : Tableau} {p q : Product} {e k x : ℕ} (h : Stands g t p e k x)
    (ok : ProdOk g t p) (hp : Larger p q) (ht : Grows t t') (hk : k < t.leaves.length) :
    Stands g t' q e k x := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hd : nth p.dst x < p.pairs.left.length := ok.dst_lt x h1
  have hr := ok.pairs.right
  have e1 := ok.edge
  have e2 := ok.leaf
  refine ⟨lt_of_lt_of_le h1 hp.dst.le, ?_, ?_, ?_, ?_⟩
  · rw [hp.edge.nth (by omega)]; exact h2
  · rw [hp.leaf.nth (by omega)]; exact h3
  · rw [hp.dst.nth h1, stateOf, hp.left.nth hd]; exact h4
  · rw [hp.dst.nth h1, setOf, hp.right.nth (by omega), ht.leaves.get hk]; exact h5

/-- Edges `lo..hi` cover graph edge `e` from a node with requirement set `q`. -/
def Covered (g : Graph) (t : Tableau) (p : Product) (q e lo hi : ℕ) : Prop :=
  ∃ c < t.cases.left.length, nth t.cases.left c = q ∧ nth t.cases.right c = nth t.letter e ∧
    ∀ k, nth t.first c ≤ k → k < nth t.first (c + 1) → ∃ x, lo ≤ x ∧ x < hi ∧ Stands g t p e k x

theorem Covered.mono {g : Graph} {t t' : Tableau} {p p' : Product} {nodes : alloc.vec.Vec Node}
    {q e lo hi : ℕ} (h : Covered g t p q e lo hi) (tok : TabOk nodes t) (ok : ProdOk g t p)
    (hp : Larger p p') (ht : Grows t t') : Covered g t' p' q e lo hi := by
  obtain ⟨c, h1, h2, h3, h4⟩ := h
  have hr := tok.cases.right
  have hf := tok.first
  refine ⟨c, lt_of_lt_of_le h1 ht.left.le, by rw [ht.left.nth h1]; exact h2,
    by rw [ht.right.nth (by omega), ht.letter]; exact h3, fun k h5 h6 => ?_⟩
  rw [ht.first.nth (by omega)] at h5 h6
  obtain ⟨x, x1, x2, x3⟩ := h4 k h5 h6
  exact ⟨x, x1, x2, x3.mono ok hp ht (by have := (tok.range c h1).2; omega)⟩

section
variable {g : Graph} {t : Tableau}

/-- Tree pointers stay in range. Edge numbers in `via` are one higher and at most `b`. -/
def Tree (p : Product) (b : ℕ) : Prop :=
  ∀ u < size p, nth p.via u ≤ b ∧ nth p.parent u < size p

/-- Outcome of looking up or adding the node for `s` and `q`. -/
structure Interned (g : Graph) (t : Tableau) (p p' : Product) (s q w via parent : ℕ) : Prop where
  ok : ProdOk g t p'
  larger : Larger p p'
  row : p'.row = p.row
  dst : p'.dst = p.dst
  edge : p'.edge = p.edge
  leaf : p'.leaf = p.leaf
  lt : w < size p'
  state : stateOf p' w = s
  set : setOf p' w = q
  tree : ∀ b, Tree p b → via ≤ b → parent < size p' → Tree p' b

@[step]
theorem intern_spec (p : Product) (s q via parent max : Usize) (ok : ProdOk g t p)
    (hs : s.val < states g) (hq : q.val < t.sets.items.length) (hm : max.val ≤ 4000000000) :
    intern p s q via parent max ⦃ o p' => ∀ w, o = some w → Interned g t p p' s.val q.val w.val via.val parent.val ⦄ := by
  have hsp : size p = p.pairs.left.length := rfl
  unfold intern
  step as ⟨i, i1, i2⟩
  · exact ok.pairs
  split
  · have hi : i.val = size p := by
      have := Vec.us_eq.mp (‹i = p.pairs.left.len›); simpa using this
    split
    · simp [WP.uncurry']
    · have hlt : size p < 4000000000 := by scalar_tac
      have h1 := ok.via
      have h2 := ok.parent
      have h3 := ok.pairs.right
      step with add_pair_spec p.pairs s q ok.pairs hlt as ⟨pr, r1, r2, r3⟩
      step as ⟨v, v1, v2⟩
      step as ⟨v', v1', v2'⟩
      have hl : pr.left.length = size p + 1 := by
        have := congrArg List.length r2; simpa using this
      intro w hw
      obtain rfl : i = w := by simpa using hw
      have L : ∀ u, nth pr.left u = if u < size p then stateOf p u else if u = size p then s.val else 0 :=
        fun u => nth_push r2 u
      have R : ∀ u, nth pr.right u = if u < size p then setOf p u else if u = size p then q.val else 0 := by
        intro u; rw [nth_push r3, h3]
      refine ⟨⟨r1, by simp only [size]; omega, by simp only [size]; omega, by simp only [size]; omega, ok.edges,
        ok.edge, ok.leaf, fun u hu => ?_, fun u hu => ?_, fun k hk => ?_, ok.edge_lt, ok.leaf_lt⟩,
        ⟨Ext.push r2, Ext.push r3, Ext.refl _, Ext.refl _, Ext.refl _⟩, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
      · simp only [size, hl] at hu
        simp only [stateOf, L]
        split
        · exact ok.state_lt u (by assumption)
        · rw [ite_eq_left (by omega)]; exact hs
      · simp only [size, hl] at hu
        simp only [setOf, R]
        split
        · exact ok.set_lt u (by assumption)
        · rw [ite_eq_left (by omega)]; exact hq
      · have := ok.dst_lt k hk; simp only [size, hl]; omega
      · simp only [size, hl]; omega
      · simp only [stateOf, L]; rw [ite_eq_right (by omega), ite_eq_left hi]
      · simp only [setOf, R]; rw [ite_eq_right (by omega), ite_eq_left hi]
      · intro b hb hv hpar u hu
        simp only [size, hl] at hu hpar ⊢
        rw [nth_push v1, nth_push v1']
        split
        · rw [ite_eq_left (by omega)]
          have := hb u (by omega); simp only [size] at this; exact ⟨this.1, by omega⟩
        · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
          exact ⟨hv, hpar⟩
  · have hi : i.val < size p := by
      have : i.val ≠ p.pairs.left.length := fun h => ‹¬ i = p.pairs.left.len› (Vec.us_eq.mpr (by simpa using h))
      simp only [size]; omega
    obtain ⟨e1, e2⟩ := i2 hi
    simp only [WP.spec_ok, WP.uncurry', Option.some.injEq]
    rintro _ rfl
    exact ⟨ok, Larger.refl p, rfl, rfl, rfl, rfl, hi, e1, e2, fun _ h _ _ => h⟩

theorem join_loop_spec {nodes : alloc.vec.Vec Node} (gok : GraphOk g) (tok : TabOk nodes t) (p : Product)
    (u e c : Usize) (lim : Limits) (k : Usize) (ok : ProdOk g t p) (hm : lim.nodes.val ≤ 4000000000)
    (hme : lim.edges.val ≤ 4000000000) (he : e.val < g.dst.length) (hc : c.val < t.cases.left.length)
    (hk : nth t.first c.val ≤ k.val) (hk' : k.val ≤ nth t.first (c.val + 1))
    (tr : Tree p p.dst.length) (hu : u.val < size p) :
    join_loop g t.first t.leaves p u e c lim k ⦃ r p' => r = true → ProdOk g t p' ∧ Larger p p' ∧
      p'.row = p.row ∧ Tree p' p'.dst.length ∧ ∀ j, k.val ≤ j → j < nth t.first (c.val + 1) →
        ∃ x, p.dst.length ≤ x ∧ x < p'.dst.length ∧ Stands g t p' e.val j x ⦄ := by
  have hf := tok.first
  have hrange := tok.range c.val hc
  have hsm := tok.cases
  unfold join_loop
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have hi1' : i1.val = nth t.first (c.val + 1) := by rw [hi1, hi]
  split
  · have hkl : k.val < i1.val := by scalar_tac
    have hkL : k.val < t.leaves.length := by omega
    split
    · simp [WP.uncurry']
    · have hdl : p.dst.length < 4000000000 := by scalar_tac
      have hd1 := ok.edge
      have hd2 := ok.leaf
      step as ⟨via, hvia⟩
      replace hvia : via.val = p.dst.length + 1 := by rw [hvia]; simp
      step as ⟨d, hd⟩
      step as ⟨l, hl⟩
      have hds : d.val < states g := by rw [hd]; exact gok.rows.target _ he
      have hls : l.next.val < t.sets.items.length := by rw [hl]; exact (tok.leaves k.val hkL).1
      step with intern_spec (g := g) (t := t) p d l.next via u lim.nodes ok hds hls hm as ⟨o, p1, h1⟩
      cases o with
      | none => simp [WP.uncurry']
      | some w =>
        obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ := h1 w rfl
        have hup : u.val < size p1 := lt_of_lt_of_le hu q2.left.le
        have tr1 := q10 via.val (fun x hx => ⟨by have := (tr x hx).1; omega, (tr x hx).2⟩) le_rfl hup
        simp only []
        rw [← q4] at hdl hvia
        have hd1' := q1.edge
        have hd2' := q1.leaf
        step as ⟨a, a1, a2⟩
        step as ⟨b, b1, b2⟩
        step as ⟨d', d1, d2⟩
        step as ⟨k1, hk1⟩
        have big : Larger p1 { p1 with dst := a, edge := b, leaf := d' } :=
          ⟨Ext.refl _, Ext.refl _, Ext.push a1, Ext.push b1, Ext.push d1⟩
        have ok' : ProdOk g t { p1 with dst := a, edge := b, leaf := d' } := by
          refine ⟨q1.pairs, q1.via, q1.parent, q1.small, by simp only []; omega, by simp only []; omega,
            by simp only []; omega, q1.state_lt, q1.set_lt, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩ <;>
            simp only [] at hx ⊢
          · rw [nth_push a1]; split
            · exact q1.dst_lt x (by assumption)
            · rw [ite_eq_left (by omega)]; exact q7
          · rw [nth_push b1]; split
            · exact q1.edge_lt x (by omega)
            · rw [ite_eq_left (by omega)]; exact he
          · rw [nth_push d1]; split
            · exact q1.leaf_lt x (by omega)
            · rw [ite_eq_left (by omega)]; exact hkL
        have here : Stands g t { p1 with dst := a, edge := b, leaf := d' } e.val k.val p1.dst.length := by
          refine ⟨by simp only []; omega, ?_, ?_, ?_, ?_⟩ <;> simp only []
          · rw [nth_push b1, ite_eq_right (by omega), ite_eq_left (by omega)]
          · rw [nth_push d1, ite_eq_right (by omega), ite_eq_left (by omega)]
          · rw [nth_push a1, ite_eq_right (by omega), ite_eq_left rfl]
            simp only [stateOf] at q8 ⊢; rw [q8, hd]
          · rw [nth_push a1, ite_eq_right (by omega), ite_eq_left rfl]
            simp only [setOf] at q9 ⊢; rw [q9, hl]
        refine WP.spec_mono (join_loop_spec gok tok _ u e c lim k1 ok' hm hme he hc (by omega) (by omega)
          (fun x hx => ⟨by have := (tr1 x hx).1; simp only []; omega, (tr1 x hx).2⟩) hup) ?_
        rintro ⟨r, p2⟩ h2 hr
        obtain ⟨z1, z2, z3, z5, z4⟩ := h2 hr
        refine ⟨z1, (q2.trans big).trans z2, by rw [z3]; exact q3, z5, fun j j1 j2 => ?_⟩
        rcases Nat.lt_or_ge k.val j with hlt | hge
        · obtain ⟨x, x1, x2, x3⟩ := z4 j (by omega) j2
          exact ⟨x, by simp only [] at x1; rw [q4] at a2; omega, x2, x3⟩
        · have : j = k.val := by omega
          subst this
          have := here.mono ok' z2 (Grows.refl t) hkL
          exact ⟨p1.dst.length, by rw [q4], this.1, this⟩
  · have : i1.val ≤ k.val := by scalar_tac
    simp only [WP.spec_ok, WP.uncurry']
    intro _
    exact ⟨ok, Larger.refl p, by trivial, tr, fun j j1 j2 => by omega⟩
termination_by nth t.first (c.val + 1) - k.val
decreasing_by (have : (1#usize).val = 1 := rfl); omega

@[step]
theorem join_spec {nodes : alloc.vec.Vec Node} (gok : GraphOk g) (tok : TabOk nodes t) (p : Product)
    (u e c : Usize) (lim : Limits) (ok : ProdOk g t p) (hm : lim.nodes.val ≤ 4000000000)
    (hme : lim.edges.val ≤ 4000000000) (he : e.val < g.dst.length) (hc : c.val < t.cases.left.length)
    (tr : Tree p p.dst.length) (hu : u.val < size p) :
    join g t p u e c lim ⦃ r p' => r = true → ProdOk g t p' ∧ Larger p p' ∧ p'.row = p.row ∧ Tree p' p'.dst.length ∧
      ∀ j, nth t.first c.val ≤ j → j < nth t.first (c.val + 1) →
        ∃ x, p.dst.length ≤ x ∧ x < p'.dst.length ∧ Stands g t p' e.val j x ⦄ := by
  unfold join
  have hf := tok.first
  step as ⟨k, hk⟩
  have := (tok.range c.val hc).1
  have hk' : k.val = nth t.first c.val := by rw [hk]
  rw [← hk']
  exact join_loop_spec gok tok p u e c lim k ok hm hme he hc (by omega) (by omega) tr hu

end

/-- What is known about formula, letters and graph while the product is built. -/
structure Setting (g : Graph) (f : Formula) (t : Tableau) : Prop where
  graph : GraphOk g
  formula : FormulaOk f g.dst.length
  tab : TabOk f.nodes t
  letters : LettersOk f g.dst.length t.letters t.letter
  length : t.letter.length = g.dst.length
  eventual : EventualOk f.nodes t.eventual

theorem Setting.grow {g : Graph} {f : Formula} {t t' : Tableau} (h : Setting g f t) (e : Grows t t')
    (ok : TabOk f.nodes t') : Setting g f t' :=
  ⟨h.graph, h.formula, ok, by rw [e.letters, e.letter]; exact h.letters, by rw [e.letter]; exact h.length,
    by rw [e.eventual]; exact h.eventual⟩

section
variable {g : Graph} {f : Formula}

theorem successors_loop_spec {P : Type _} {inst : Poll P} (ans : Answers inst) (t : Tableau) (p : Product)
    (u : Usize) (lim : Limits) (poll : P) (s q e : Usize) (st : Setting g f t) (ok : ProdOk g t p)
    (hm : lim.nodes.val ≤ 4000000000) (hme : lim.edges.val ≤ 4000000000) (hs : s.val < states g)
    (hq : q.val < t.sets.items.length) (he : nth g.row s.val ≤ e.val) (he' : e.val ≤ nth g.row (s.val + 1))
    (tr : Tree p p.dst.length) (hu : u.val < size p) :
    successors_loop inst g.roots g.row g.dst f t p u lim poll s q e ⦃ r t' p' _ => r = true →
      Setting g f t' ∧ ProdOk g t' p' ∧ Grows t t' ∧ Larger p p' ∧ p'.row = p.row ∧ Tree p' p'.dst.length ∧
      ∀ x, e.val ≤ x → x < nth g.row (s.val + 1) → Covered g t' p' q.val x p.dst.length p'.dst.length ⦄ := by
  have hrow := st.graph.rows.length
  unfold successors_loop
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have hi1' : i1.val = nth g.row (s.val + 1) := by rw [hi1, hi]
  split
  · have hlt : e.val < i1.val := by scalar_tac
    have heE : e.val < g.dst.length := st.graph.rows.lt_edges hs (by omega)
    step with poll_spec' ans poll as ⟨go, poll1⟩
    split
    · have hll := st.length
      step as ⟨a, ha⟩
      have haL : a.val < t.letters.items.length := by rw [ha]; exact (st.letters.edge _ heE).1
      step with case_spec ans t q a poll1 st.formula.nodes st.formula.small st.tab hq haL as ⟨o, t1, poll2, h1⟩
      cases o with
      | none => simp [WP.uncurry']
      | some c =>
        obtain ⟨c1, c2, c3, c4, c5⟩ := h1 c rfl
        have st1 := st.grow c2 c1
        have ok1 := ok.grow c2
        simp only []
        step with join_spec (g := g) st.graph c1 p u e c lim ok1 hm hme heE c3 tr hu as ⟨r1, p1, h2⟩
        split
        · obtain ⟨d1, d2, d3, d5, d4⟩ := h2 (by assumption)
          step as ⟨e1, he1⟩
          refine WP.spec_mono (successors_loop_spec ans t1 p1 u lim poll2 s q e1 st1 d1 hm hme hs
            (lt_of_lt_of_le hq c2.sets.le) (by omega) (by omega) d5 (lt_of_lt_of_le hu d2.left.le)) ?_
          rintro ⟨r, t2, p2, p'⟩ h3 hr
          obtain ⟨z1, z2, z3, z4, z5, z7, z6⟩ := h3 hr
          refine ⟨z1, z2, c2.trans z3, d2.trans z4, by rw [z5, d3], z7, fun x x1 x2 => ?_⟩
          rcases Nat.lt_or_ge e.val x with hx | hx
          · obtain ⟨c', w1, w2, w3, w4⟩ := z6 x (by omega) x2
            refine ⟨c', w1, w2, w3, fun k k1 k2 => ?_⟩
            obtain ⟨y, y1, y2, y3⟩ := w4 k k1 k2
            exact ⟨y, by have := d2.dst.le; omega, y2, y3⟩
          · have : x = e.val := by omega
            subst this
            have cov : Covered g t1 p1 q.val e.val p.dst.length p1.dst.length :=
              ⟨c.val, c3, c4, by rw [c5, c2.letter, ha], fun k k1 k2 => d4 k k1 k2⟩
            obtain ⟨c', w1, w2, w3, w4⟩ := cov.mono c1 d1 z4 z3
            refine ⟨c', w1, w2, w3, fun k k1 k2 => ?_⟩
            obtain ⟨y, y1, y2, y3⟩ := w4 k k1 k2
            exact ⟨y, y1, by have := z4.dst.le; omega, y3⟩
        · simp [WP.uncurry']
    · simp [WP.uncurry']
  · have : i1.val ≤ e.val := by scalar_tac
    simp only [WP.spec_ok, WP.uncurry']
    intro _
    exact ⟨st, ok, Grows.refl t, Larger.refl p, by trivial, tr, fun x x1 x2 => by omega⟩
termination_by nth g.row (s.val + 1) - e.val
decreasing_by (have : (1#usize).val = 1 := rfl); omega

theorem start_nodes_loop_spec (t : Tableau) (p : Product) (q : Usize) (lim : Limits) (i : Usize)
    (gok : GraphOk g) (ok : ProdOk g t p) (hm : lim.nodes.val ≤ 4000000000)
    (hq : q.val < t.sets.items.length)
    (tr : Tree p 0) (hp : ∀ j < i.val, ∃ u < size p, stateOf p u = nth g.roots j ∧ setOf p u = q.val) :
    start_nodes_loop g p q lim i ⦃ r p' => r = true → ProdOk g t p' ∧ p'.row = p.row ∧ p'.dst = p.dst ∧ Tree p' 0 ∧
      ∀ j < g.roots.length, ∃ u < size p', stateOf p' u = nth g.roots j ∧ setOf p' u = q.val ⦄ := by
  have hsp : size p = p.pairs.left.length := rfl
  unfold start_nodes_loop
  simp only []
  split
  · have hlt : i.val < g.roots.length := by scalar_tac
    step as ⟨s, hs⟩
    have hs' : s.val < states g := by rw [hs]; exact gok.roots _ hlt
    step with intern_spec (g := g) (t := t) p s q 0#usize 0#usize lim.nodes ok hs' hq hm as ⟨o, p1, h1⟩
    cases o with
    | none => simp [WP.uncurry']
    | some w =>
      obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ := h1 w rfl
      have tr1 := q10 0 tr (by simp) (Nat.lt_of_le_of_lt (Nat.zero_le _) q7)
      simp only []
      step as ⟨j, hj⟩
      refine WP.spec_mono (start_nodes_loop_spec t p1 q lim j gok q1 hm hq tr1 (fun x hx => ?_)) ?_
      · rcases Nat.lt_or_ge x i.val with hlt' | hge
        · obtain ⟨u, u1, u2, u3⟩ := hp x hlt'
          have hr := ok.pairs.right
          exact ⟨u, lt_of_lt_of_le u1 q2.left.le, by rw [stateOf, q2.left.nth u1]; exact u2,
            by rw [setOf, q2.right.nth (by omega)]; exact u3⟩
        · have : x = i.val := by omega
          subst this
          exact ⟨w.val, q7, by rw [q8, hs], q9⟩
      · rintro ⟨r, p2⟩ h2 hr
        obtain ⟨z1, z2, z3, z5, z4⟩ := h2 hr
        exact ⟨z1, z2.trans q3, z3.trans q4, z5, z4⟩
  · have : g.roots.length ≤ i.val := by scalar_tac
    simp only [WP.spec_ok, WP.uncurry']
    intro _
    exact ⟨ok, by trivial, by trivial, tr, fun j hj => hp j (by omega)⟩
termination_by g.roots.length - i.val
decreasing_by scalar_decr_tac

/-- The finished product. -/
structure Closed (g : Graph) (f : Formula) (t : Tableau) (p : Product) (q : ℕ) : Prop where
  setting : Setting g f t
  ok : ProdOk g t p
  rows : RowsOk p.row p.dst (size p)
  tree : Tree p p.dst.length
  roots : ∀ j < g.roots.length, ∃ u < size p, stateOf p u = nth g.roots j ∧ setOf p u = q
  covered : ∀ u < size p, ∀ e, nth g.row (stateOf p u) ≤ e → e < nth g.row (stateOf p u + 1) →
    Covered g t p (setOf p u) e (nth p.row u) (nth p.row (u + 1))

theorem explore_loop_spec {P : Type _} {inst : Poll P} (ans : Answers inst) (t : Tableau) (p : Product)
    (lim : Limits) (poll : P) (u : Usize) (q : ℕ) (set0 : alloc.vec.Vec U8) (st : Setting g f t) (ok : ProdOk g t p)
    (hm : lim.nodes.val ≤ 4000000000) (hme : lim.edges.val ≤ 4000000000) (hu : u.val ≤ size p)
    (hq : q < t.sets.items.length) (hset : t.sets.items.val[q]! = set0)
    (hr : p.row.length = u.val + 1) (h0 : nth p.row 0 = 0) (hl : nth p.row u.val = p.dst.length)
    (hmono : ∀ v < u.val, nth p.row v ≤ nth p.row (v + 1)) (tr : Tree p p.dst.length)
    (roots : ∀ j < g.roots.length, ∃ u < size p, stateOf p u = nth g.roots j ∧ setOf p u = q)
    (cov : ∀ v < u.val, ∀ e, nth g.row (stateOf p v) ≤ e → e < nth g.row (stateOf p v + 1) →
      Covered g t p (setOf p v) e (nth p.row v) (nth p.row (v + 1))) :
    explore_loop inst g f t p lim poll u ⦃ r t' p' _ => r = true →
      Closed g f t' p' q ∧ t'.sets.items.val[q]! = set0 ⦄ := by
  have hsp : size p = p.pairs.left.length := rfl
  unfold explore_loop
  simp only []
  split
  · have hlt : u.val < size p := by scalar_tac
    have hsz := ok.small
    have hri := ok.pairs.right
    unfold successors
    have hs : stateOf p u.val < states g := ok.state_lt _ hlt
    have hgr := st.graph.rows.length
    step as ⟨s, hs'⟩
    step as ⟨a, ha⟩
    have hs2 : s.val = stateOf p u.val := by rw [hs']
    have ha2 : a.val = setOf p u.val := by rw [ha]
    step as ⟨e, he⟩
    have he2 : e.val = nth g.row s.val := by rw [he]
    step with successors_loop_spec ans t p u lim poll s a e st ok hm hme (by omega)
      (by rw [ha2]; exact ok.set_lt _ hlt) (by omega) (by rw [he2]; exact st.graph.rows.mono _ (by omega)) tr hlt
      as ⟨r1, t1, p1, poll1, h1⟩
    split
    · obtain ⟨z1, z2, z3, z4, z5, z7, z6⟩ := h1 (by assumption)
      have hdle := z4.dst.le
      have hr1 : p1.row.length = u.val + 1 := by rw [z5]; exact hr
      step as ⟨row, w1, w2⟩
      step as ⟨u1, hu1⟩
      have hsz1 : size p ≤ size p1 := z4.left.le
      have rw_ : ∀ x, nth row x = if x < u.val + 1 then nth p.row x else if x = u.val + 1 then p1.dst.length else 0 := by
        intro x; rw [nth_push w1, hr1, z5]; simp
      have okr : ProdOk g t1 { p1 with row := row } := { z2 with }
      have big : Larger p { p1 with row := row } := ⟨z4.1, z4.2, z4.3, z4.4, z4.5⟩
      have stS : ∀ v < size p, stateOf { p1 with row := row } v = stateOf p v ∧ setOf { p1 with row := row } v = setOf p v :=
        fun v hv => ⟨z4.left.nth hv, z4.right.nth (by omega)⟩
      refine explore_loop_spec ans t1 { p1 with row := row } lim poll1 u1 q set0 z1 okr hm hme
        (by simp only [size] at hsz1 hlt ⊢; omega) (lt_of_lt_of_le hq z3.sets.le)
        (by rw [z3.sets.get hq]; exact hset) (by simp only []; omega) ?_ ?_ ?_ z7 ?_ ?_
      · simp only [rw_]; rw [ite_eq_left (by omega)]; exact h0
      · simp only [rw_]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      · intro v hv
        simp only [rw_]
        rcases Nat.lt_or_ge v u.val with hv' | hv'
        · rw [ite_eq_left (by omega), ite_eq_left (by omega)]; exact hmono v hv'
        · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega), show v = u.val by omega, hl]
          exact hdle
      · intro j hj
        obtain ⟨v, v1, v2, v3⟩ := roots j hj
        obtain ⟨e1, e2⟩ := stS v v1
        exact ⟨v, lt_of_lt_of_le v1 hsz1, by rw [e1]; exact v2, by rw [e2]; exact v3⟩
      · intro v hv x x1 x2
        obtain ⟨e1, e2⟩ := stS v (by omega)
        rw [e1] at x1 x2
        rw [e2]
        simp only [rw_]
        rcases Nat.lt_or_ge v u.val with hv' | hv'
        · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
          exact (cov v hv' x x1 x2).mono st.tab ok big z3
        · have : v = u.val := by omega
          subst this
          rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega), hl, ← ha2]
          rw [← hs2] at x1 x2
          have := z6 x (by omega) x2
          exact this.mono z1.tab z2 ⟨Ext.refl _, Ext.refl _, Ext.refl _, Ext.refl _, Ext.refl _⟩ (Grows.refl t1)
    · simp [WP.uncurry']
  · have hu' : u.val = size p := by
      have h1 : ¬ u.val < p.pairs.left.len.val := fun h => ‹¬ u < p.pairs.left.len› (Vec.us_lt.mpr h)
      have h2 : p.pairs.left.len.val = p.pairs.left.length := by simp
      omega
    simp only [WP.spec_ok, WP.uncurry']
    intro _
    refine ⟨⟨st, ok, ⟨by omega, h0, by rw [← hu']; exact hl, fun v hv => hmono v (by omega), ok.dst_lt⟩, tr, roots,
      fun v hv => cov v (by omega)⟩, hset⟩
termination_by 4000000000 - u.val
decreasing_by (have : (1#usize).val = 1 := rfl); simp only [size] at *; omega

theorem explore_spec {P : Type _} {inst : Poll P} (ans : Answers inst) (t : Tableau) (p : Product)
    (q : Usize) (lim : Limits) (poll : P) (st : Setting g f t) (ok : ProdOk g t p)
    (hm : lim.nodes.val ≤ 4000000000) (hme : lim.edges.val ≤ 4000000000)
    (hq : q.val < t.sets.items.length) (hr : p.row.length = 1) (h0 : nth p.row 0 = 0)
    (hd : p.dst.length = 0) (hz : size p = 0) :
    explore inst g f t p q lim poll ⦃ r t' p' _ => r = true → Closed g f t' p' q.val ∧
      t'.sets.items.val[q.val]! = t.sets.items.val[q.val]! ⦄ := by
  unfold explore
  step with start_nodes_loop_spec t p q lim 0#usize st.graph ok hm hq (fun x hx => by omega) (fun j hj => by simp at hj)
    as ⟨b, p1, h1⟩
  split
  · obtain ⟨z1, z2, z3, z5, z4⟩ := h1 (by assumption)
    exact explore_loop_spec ans t p1 lim poll 0#usize q.val _ st z1 hm hme (by simp) hq rfl
      (by rw [z2, hr]; rfl) (by rw [z2]; exact h0) (by rw [z2, z3, hd]; exact h0)
      (fun v hv => by simp at hv) (by rw [z3, hd]; exact z5) z4 (fun v hv => by simp at hv)
  · simp [WP.uncurry']

end
end kernel.kernel
