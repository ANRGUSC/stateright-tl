import Proofs.Tableau
/-!
Letters of edges and the memoised cases of the tableau. A case is complete: for
every moment that fits its letter and meets its requirement set, one of its
leaves carries exactly the requirements that hold next.
-/
open Aeneas Aeneas.Std Result Spec

attribute [-simp] List.getElem!_eq_getElem?_getD

namespace kernel.kernel

theorem poll_spec' {P : Type _} {inst : Poll P} (ans : Answers inst) (p : P) :
    inst.poll p ⦃ _ _ => True ⦄ := by
  obtain ⟨⟨a, b⟩, h⟩ := ans p
  rw [h]; simp

section
variable {nodes : alloc.vec.Vec Node} {L : alloc.vec.Vec U8} {atoms : ℕ}

theorem Added.get {m pos : ℕ} {work work' : alloc.vec.Vec Branch} (h : Added m pos work work') :
    Ext work work' ∧ work'.length ≤ work.length + 1 ∧
    ∀ i, work.length ≤ i → i < work'.length → BranchOk m work'.val[i]! := by
  rcases h with rfl | ⟨w, hw, h1, _⟩
  · exact ⟨Ext.refl _, by omega, fun i h1 h2 => by omega⟩
  · have hl : work'.length = work.length + 1 := by
      have := congrArg List.length hw; simpa using this
    refine ⟨Ext.push hw, by omega, fun i h2 h3 => ?_⟩
    rw [get_push hw, ite_eq_right (by omega), ite_eq_left (by omega)]; exact h1

theorem Split.get {T : Moment} {r : Bool} {b' : Branch} {work work' : alloc.vec.Vec Branch}
    (h : Split nodes T r b' work work') : (r = true ∧ Good nodes T b') ∨
      ∃ i, work.length ≤ i ∧ i < work'.length ∧ Good nodes T work'.val[i]! := by
  rcases h with h | ⟨w, hw, hg⟩
  · exact Or.inl h
  · have hl : work'.length = work.length + 1 := by
      have := congrArg List.length hw; simpa using this
    refine Or.inr ⟨work.length, le_rfl, by omega, ?_⟩
    rw [get_push hw, ite_eq_right (by omega), ite_eq_left rfl]; exact hg

theorem finish_loop_spec (b : Branch) (work : alloc.vec.Vec Branch) (hN : NodesOk nodes atoms)
    (hL : LetterOk nodes L) (hb : BranchOk nodes.length b) (hw : work.length ≤ 4000000000) :
    finish_loop nodes L b work ⦃ r b' work' => BranchOk nodes.length b' ∧ Ext work work' ∧
      work'.length ≤ 4000000000 ∧
      (∀ i, work.length ≤ i → i < work'.length → BranchOk nodes.length work'.val[i]!) ∧
      ∀ T : Moment, Local nodes T → Compat L T.now → Good nodes T b → work'.length < 4000000000 →
        (r = true ∧ Good nodes T b') ∨
        ∃ i, work.length ≤ i ∧ i < work'.length ∧ Good nodes T work'.val[i]! ⦄ := by
  unfold finish_loop
  split
  · have hp : 0 < b.pos.val := by scalar_tac
    simp only []
    split
    · simp only [WP.spec_ok, WP.uncurry']
      exact ⟨hb, Ext.refl _, hw, fun i h1 h2 => by omega, fun T _ _ _ h => by scalar_tac⟩
    · have hw' : work.length < 4000000000 := by scalar_tac
      step with resolve_spec b work hN hL hb hp hw' as ⟨r, b1, w1, q1, q2, q3, q4⟩
      obtain ⟨a1, a2, a3⟩ := q3.get
      split
      · refine WP.spec_mono (finish_loop_spec b1 w1 hN hL q1 (by omega)) ?_
        rintro ⟨r2, b2, w2⟩ ⟨p1, p2, p3, p4, p5⟩
        refine ⟨p1, a1.trans p2, p3, fun i h1 h2 => ?_, fun T hT1 hT2 hg hl => ?_⟩
        · rcases Nat.lt_or_ge i w1.length with hlt | hge
          · rw [p2.get hlt]; exact a3 i h1 hlt
          · exact p4 i hge h2
        · rcases (q4 T hT1 hT2 hg).get with ⟨_, g⟩ | ⟨i, i1, i2, g⟩
          · rcases p5 T hT1 hT2 g hl with h | ⟨i, i1, i2, g⟩
            · exact Or.inl h
            · exact Or.inr ⟨i, by have := a1.le; omega, i2, g⟩
          · exact Or.inr ⟨i, i1, by have := p2.le; omega, by rw [p2.get i2]; exact g⟩
      · simp only [WP.spec_ok, WP.uncurry']
        refine ⟨q1, a1, by omega, a3, fun T hT1 hT2 hg _ => ?_⟩
        exact Or.inr ((q4 T hT1 hT2 hg).get.resolve_left (fun h => absurd h.1 (by assumption)))
  · simp only [WP.spec_ok, WP.uncurry']
    exact ⟨hb, Ext.refl _, hw, fun i h1 h2 => by omega, fun T _ _ hg _ => Or.inl ⟨by trivial, hg⟩⟩
termination_by b.pos.val
decreasing_by omega

/-- Requirement sets have one code per subformula. -/
def SetsOk (m : ℕ) (sets : Pool) : Prop :=
  ∀ q < sets.items.length, (sets.items.val[q]!).length = m ∧ Codes sets.items.val[q]!

def LeavesOk (m : ℕ) (sets : Pool) (leaves : alloc.vec.Vec Leaf) : Prop :=
  ∀ k < leaves.length, (leaves.val[k]!).next.val < sets.items.length ∧ (leaves.val[k]!).defer.length = m

/-- The next requirements of the leaf hold, and it only puts off what is unmet. -/
structure GoodLeaf (nodes : alloc.vec.Vec Node) (T : Moment) (sets : Pool) (l : Leaf) : Prop where
  next : Compat sets.items.val[l.next.val]! T.next
  defer : ∀ i < nodes.length, bit l.defer i → Unmet T i nodes.val[i]!

theorem GoodLeaf.mono {T : Moment} {sets sets' : Pool} {l : Leaf} (h : GoodLeaf nodes T sets l)
    (he : Ext sets.items sets'.items) (hl : l.next.val < sets.items.length) :
    GoodLeaf nodes T sets' l := ⟨by rw [he.get hl]; exact h.next, h.defer⟩

/-- Outcome of resolving branches `i..` of `work`. -/
structure Resolved (nodes : alloc.vec.Vec Node) (L : alloc.vec.Vec U8) (letters sets : Pool)
    (leaves : alloc.vec.Vec Leaf) (work : alloc.vec.Vec Branch) (i : ℕ)
    (r : Bool) (letters' sets' : Pool) (leaves' : alloc.vec.Vec Leaf) : Prop where
  lettersEq : letters' = letters
  pool : PoolOk sets'
  setsExt : Ext sets.items sets'.items
  setsOk : SetsOk nodes.length sets'
  leavesExt : Ext leaves leaves'
  leavesOk : LeavesOk nodes.length sets' leaves'
  complete : r = true → ∀ T : Moment, Local nodes T → Compat L T.now →
    (∃ j, i ≤ j ∧ j < work.length ∧ Good nodes T work.val[j]!) →
    ∃ k, leaves.length ≤ k ∧ k < leaves'.length ∧ GoodLeaf nodes T sets' leaves'.val[k]!

theorem resolve_all_loop_spec {P : Type _} {inst : Poll P} (ans : Answers inst) (letters sets : Pool)
    (leaves : alloc.vec.Vec Leaf) (a : Usize) (poll : P) (work : alloc.vec.Vec Branch) (i : Usize)
    (hN : NodesOk nodes atoms) (ha : a.val < letters.items.length)
    (hL : LetterOk nodes letters.items.val[a.val]!) (ok : PoolOk sets) (hS : SetsOk nodes.length sets)
    (hv : LeavesOk nodes.length sets leaves) (hw : work.length ≤ 4000000000)
    (hi : i.val ≤ work.length)
    (hwb : ∀ j < work.length, BranchOk nodes.length work.val[j]!) :
    resolve_all_loop inst nodes letters sets leaves a poll work i ⦃ r letters' sets' leaves' _ =>
      Resolved nodes letters.items.val[a.val]! letters sets leaves work i.val r letters' sets' leaves' ⦄ := by
  have stop : ∀ (s : Pool) (r : Bool) (p' : P), r = false → PoolOk s → Ext sets.items s.items →
      SetsOk nodes.length s →
      Resolved nodes letters.items.val[a.val]! letters sets leaves work i.val r letters s leaves := by
    intro s r _ hr h1 h2 h3
    exact ⟨rfl, h1, h2, h3, Ext.refl _, fun k hk => ⟨by have := (hv k hk).1; have := h2.le; omega, (hv k hk).2⟩,
      fun h => absurd h (by rw [hr]; simp)⟩
  unfold resolve_all_loop
  simp only []
  split
  · have hiw : i.val < work.length := by scalar_tac
    step with poll_spec' ans poll as ⟨go, poll1⟩
    split
    · step as ⟨b, hb⟩
      step as ⟨b2, hb2⟩
      step as ⟨L, hLe⟩
      rw [hb2]
      have hbk : BranchOk nodes.length b := by rw [hb]; exact hwb _ hiw
      rw [← hLe] at hL
      step with finish_loop_spec b work hN hL hbk hw as ⟨live, b3, w1, q1, q2, q3, q4, q5⟩
      split
      · simp only [WP.spec_ok, WP.uncurry']
        exact stop sets false poll1 rfl ok (Ext.refl _) hS
      · split
        · simp only [WP.spec_ok, WP.uncurry']
          exact stop sets false poll1 rfl ok (Ext.refl _) hS
        · have hw1 : w1.length < 4000000000 := by scalar_tac
          have hl1 : leaves.length < 4000000000 := by scalar_tac
          have hw1b : ∀ j < w1.length, BranchOk nodes.length w1.val[j]! := by
            intro j hj
            rcases Nat.lt_or_ge j work.length with hlt | hge
            · rw [q2.get hlt]; exact hwb j hlt
            · exact q4 j hge hj
          split
          · rename_i hlive
            step with number_spec sets b3.next ok as ⟨o, s1, n1⟩
            have hS1 : SetsOk nodes.length s1 :=
              n1.all (Q := fun v => v.length = nodes.length ∧ Codes v) hS ⟨q1.next, q1.nextCodes⟩
            cases o with
            | none =>
              simp only [WP.spec_ok, WP.uncurry']
              exact stop s1 false poll1 rfl n1.1 n1.ext hS1
            | some next =>
              obtain ⟨n2, n3⟩ := n1.2.2 next rfl
              simp only []
              step as ⟨l1, l2, l3⟩
              step as ⟨j, hj⟩
              have hv1 : LeavesOk nodes.length s1 l1 := by
                intro k hk
                rw [get_push l2]
                split
                · have := hv k (by assumption); have := n1.ext.le; exact ⟨by omega, (hv k (by assumption)).2⟩
                · rw [ite_eq_left (by omega)]; exact ⟨n2, q1.defer⟩
              refine WP.spec_mono (resolve_all_loop_spec ans letters s1 l1 a poll1 w1 j hN ha
                (by rw [← hLe]; exact hL) n1.1 hS1 hv1 (by omega) (by have := q2.le; omega) hw1b) ?_
              rintro ⟨r, L', s', l', p'⟩ ⟨p1, p2, p3, p4, p5, p6, p7⟩
              refine ⟨p1, p2, n1.ext.trans p3, p4, (Ext.push l2).trans p5, p6, fun hr T hT1 hT2 => ?_⟩
              rintro ⟨x, x1, x2, x3⟩
              have cont : (∃ y, j.val ≤ y ∧ y < w1.length ∧ Good nodes T w1.val[y]!) →
                  ∃ k, leaves.length ≤ k ∧ k < l'.length ∧ GoodLeaf nodes T s' l'.val[k]! := by
                intro hh
                obtain ⟨k, k1, k2, k3⟩ := p7 hr T hT1 hT2 hh
                exact ⟨k, by omega, k2, k3⟩
              rcases Nat.lt_or_ge i.val x with hlt | hge
              · exact cont ⟨x, by omega, by have := q2.le; omega, by rw [q2.get x2]; exact x3⟩
              · have hxi : x = i.val := by omega
                rw [hxi, ← hb] at x3
                rw [← hLe] at hT2
                rcases q5 T hT1 hT2 x3 hw1 with ⟨_, g⟩ | ⟨y, y1, y2, y3⟩
                · refine ⟨leaves.length, le_rfl, by have := p5.le; omega, ?_⟩
                  have hg : l'.val[leaves.length]! = { next := next, defer := b3.defer } := by
                    rw [p5.get (by omega), get_push l2, ite_eq_right (by omega), ite_eq_left rfl]
                  rw [hg]
                  exact GoodLeaf.mono (sets := s1) ⟨by simp only []; rw [n3]; exact g.next, g.defer⟩ p3 n2
                · exact cont ⟨y, by omega, y2, y3⟩
          · rename_i hlive
            step as ⟨j, hj⟩
            refine WP.spec_mono (resolve_all_loop_spec ans letters sets leaves a poll1 w1 j hN ha
              (by rw [← hLe]; exact hL) ok hS hv (by omega) (by have := q2.le; omega) hw1b) ?_
            rintro ⟨r, L', s', l', p'⟩ ⟨p1, p2, p3, p4, p5, p6, p7⟩
            refine ⟨p1, p2, p3, p4, p5, p6, fun hr T hT1 hT2 => ?_⟩
            rintro ⟨x, x1, x2, x3⟩
            refine p7 hr T hT1 hT2 ?_
            rcases Nat.lt_or_ge i.val x with hlt | hge
            · exact ⟨x, by omega, by have := q2.le; omega, by rw [q2.get x2]; exact x3⟩
            · have hxi : x = i.val := by omega
              rw [hxi, ← hb] at x3
              rw [← hLe] at hT2
              rcases q5 T hT1 hT2 x3 hw1 with ⟨h, _⟩ | ⟨y, y1, y2, y3⟩
              · exact absurd h hlive
              · exact ⟨y, by omega, y2, y3⟩
    · simp only [WP.spec_ok, WP.uncurry']
      exact stop sets false poll1 rfl ok (Ext.refl _) hS
  · have hiw : work.length ≤ i.val := by scalar_tac
    simp only [WP.spec_ok, WP.uncurry']
    refine ⟨rfl, ok, Ext.refl _, hS, Ext.refl _, hv, fun _ T _ _ => ?_⟩
    rintro ⟨x, x1, x2, _⟩; omega
termination_by 4000000000 - i.val
decreasing_by all_goals (have : (1#usize).val = 1 := rfl); omega

/-- Outcome of resolving set `q` against letter `a`. -/
structure SetResolved (nodes : alloc.vec.Vec Node) (t : Tableau) (q a : ℕ) (r : Bool) (t' : Tableau) :
    Prop where
  same : t' = { t with sets := t'.sets, leaves := t'.leaves }
  pool : PoolOk t'.sets
  setsExt : Ext t.sets.items t'.sets.items
  setsOk : SetsOk nodes.length t'.sets
  leavesExt : Ext t.leaves t'.leaves
  leavesOk : LeavesOk nodes.length t'.sets t'.leaves
  complete : r = true → ∀ T : Moment, Local nodes T → Compat t.letters.items.val[a]! T.now →
    Compat t.sets.items.val[q]! T.now →
    ∃ k, t.leaves.length ≤ k ∧ k < t'.leaves.length ∧ GoodLeaf nodes T t'.sets t'.leaves.val[k]!

theorem resolve_all_spec {P : Type _} {inst : Poll P} (ans : Answers inst) (t : Tableau) (q a : Usize)
    (poll : P) (hN : NodesOk nodes atoms) (hm : nodes.length ≤ 1000000000)
    (hq : q.val < t.sets.items.length) (ha : a.val < t.letters.items.length)
    (hL : LetterOk nodes t.letters.items.val[a.val]!) (ok : PoolOk t.sets)
    (hS : SetsOk nodes.length t.sets) (hv : LeavesOk nodes.length t.sets t.leaves) :
    resolve_all inst nodes t q a poll ⦃ r t' _ => SetResolved nodes t q.val a.val r t' ⦄ := by
  obtain ⟨s1, s2⟩ := hS q.val hq
  unfold resolve_all
  simp only []
  step as ⟨set, hset⟩
  step as ⟨set', hset'⟩
  step as ⟨z, z1, z2⟩
  step as ⟨f, f1, f2⟩
  step as ⟨w, w1, w2⟩
  have hzl : z.length = nodes.length := by rw [z2]; simp
  have hfl : f.length = nodes.length := by rw [f2]; simp
  have hz : ∀ i, dig z i = 0 := by
    intro i; rw [dig, z1, Vec.getElem!_replicate]; split <;> rfl
  have hf : ∀ i, ¬ bit f i := by
    intro i; rw [bit, f1, Vec.getElem!_replicate]; split <;> simp
  have hw0 : w.length = 1 := w2
  have hwg : w.val[0]! = { pos := nodes.len, now := set', next := z, defer := f } := by rw [w1]; rfl
  have hbr : BranchOk nodes.length w.val[0]! := by
    rw [hwg]
    refine ⟨by simp, by simp only []; rw [hset', hset]; exact s1, hzl, hfl, by simp only []; rw [hset', hset]; exact s2, ?_⟩
    intro i _; simp only []; rw [hz]; omega
  step with resolve_all_loop_spec ans t.letters t.sets t.leaves a poll w 0#usize hN ha hL ok hS hv
    (by omega) (by simp) (fun j hj => by rw [show j = 0 by omega]; exact hbr) as ⟨r, L', S', l', p', hr⟩
  obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := hr
  subst q1
  refine ⟨rfl, q2, q3, q4, q5, q6, fun hr T h1 h2 h3 => ?_⟩
  refine q7 hr T h1 h2 ⟨0, by simp, by omega, ?_⟩
  rw [hwg]
  refine ⟨?_, fun i hi => ?_, fun i _ hb => absurd hb (hf i)⟩
  · simp only []; rw [hset', hset]; exact h3
  · simp only [hz]; exact ⟨fun h => by omega, fun h => by omega⟩

/-- Leaves `lo..hi` cover every moment that fits the letter and meets the set. -/
def Complete (nodes : alloc.vec.Vec Node) (L set : alloc.vec.Vec U8) (sets : Pool)
    (leaves : alloc.vec.Vec Leaf) (lo hi : ℕ) : Prop :=
  ∀ T : Moment, Local nodes T → Compat L T.now → Compat set T.now →
    ∃ k, lo ≤ k ∧ k < hi ∧ GoodLeaf nodes T sets leaves.val[k]!

/-- The invariant of the tableau. -/
structure TabOk (nodes : alloc.vec.Vec Node) (t : Tableau) : Prop where
  sets : PoolOk t.sets
  setsOk : SetsOk nodes.length t.sets
  letters : ∀ a < t.letters.items.length, LetterOk nodes t.letters.items.val[a]!
  leaves : LeavesOk nodes.length t.sets t.leaves
  cases : PairsOk t.cases
  first : t.first.length = t.cases.left.length + 1
  last : nth t.first t.cases.left.length = t.leaves.length
  case_set : ∀ c < t.cases.left.length, nth t.cases.left c < t.sets.items.length
  case_letter : ∀ c < t.cases.left.length, nth t.cases.right c < t.letters.items.length
  range : ∀ c < t.cases.left.length, nth t.first c ≤ nth t.first (c + 1) ∧ nth t.first (c + 1) ≤ t.leaves.length
  complete : ∀ c < t.cases.left.length, Complete nodes t.letters.items.val[nth t.cases.right c]!
    t.sets.items.val[nth t.cases.left c]! t.sets t.leaves (nth t.first c) (nth t.first (c + 1))

/-- Everything in `t` keeps its number in `t'`. -/
structure Grows (t t' : Tableau) : Prop where
  letters : t'.letters = t.letters
  letter : t'.letter = t.letter
  eventual : t'.eventual = t.eventual
  sets : Ext t.sets.items t'.sets.items
  leaves : Ext t.leaves t'.leaves
  left : Ext t.cases.left t'.cases.left
  right : Ext t.cases.right t'.cases.right
  first : Ext t.first t'.first

theorem Grows.refl (t : Tableau) : Grows t t :=
  ⟨rfl, rfl, rfl, Ext.refl _, Ext.refl _, Ext.refl _, Ext.refl _, Ext.refl _⟩
theorem Grows.trans {t u v : Tableau} (h1 : Grows t u) (h2 : Grows u v) : Grows t v :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2, h2.3.trans h1.3, h1.4.trans h2.4, h1.5.trans h2.5, h1.6.trans h2.6,
    h1.7.trans h2.7, h1.8.trans h2.8⟩

theorem Complete.mono {S S' : Pool} {l l' : alloc.vec.Vec Leaf} {set set' : alloc.vec.Vec U8} {lo hi : ℕ}
    (h : Complete nodes L set S l lo hi) (hS : Ext S.items S'.items) (hl : Ext l l') (hh : hi ≤ l.length)
    (hv : LeavesOk nodes.length S l) (e : set' = set) : Complete nodes L set' S' l' lo hi := by
  intro T h1 h2 h3
  obtain ⟨k, k1, k2, k3⟩ := h T h1 h2 (e ▸ h3)
  have hk : k < l.length := by omega
  exact ⟨k, k1, k2, by rw [hl.get hk]; exact k3.mono hS (hv k hk).1⟩

@[step]
theorem case_spec {P : Type _} {inst : Poll P} (ans : Answers inst) (t : Tableau) (q a : Usize) (poll : P)
    (hN : NodesOk nodes atoms) (hm : nodes.length ≤ 1000000000) (ok : TabOk nodes t)
    (hq : q.val < t.sets.items.length) (ha : a.val < t.letters.items.length) :
    case inst nodes t q a poll ⦃ o t' _ => ∀ c, o = some c → TabOk nodes t' ∧ Grows t t' ∧
      c.val < t'.cases.left.length ∧ nth t'.cases.left c.val = q.val ∧ nth t'.cases.right c.val = a.val ⦄ := by
  unfold kernel.case
  step as ⟨c, c1, c2⟩
  · exact ok.cases
  split
  · have hc : c.val = t.cases.left.length := by scalar_tac
    split
    · simp [WP.uncurry']
    · have hcl : t.cases.left.length < 4000000000 := by scalar_tac
      step with resolve_all_spec ans t q a poll hN hm hq ha (ok.letters _ ha) ok.sets ok.setsOk ok.leaves
        as ⟨r, t1, p1, h1⟩
      obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := h1
      generalize t1.sets = S' at q1 q2 q3 q4 q6 q7
      generalize t1.leaves = l' at q1 q5 q6 q7
      subst q1
      split
      · rename_i hr
        have hpairs := ok.cases
        step with add_pair_spec t.cases q a ok.cases hcl as ⟨pr, r1, r2, r3⟩
        have hfirst := ok.first
        step as ⟨fs, g1, g2⟩
        have hleft : pr.left.length = t.cases.left.length + 1 := by
          have := congrArg List.length r2; simpa using this
        have hlast := ok.last
        have hll := q5.le
        intro c' hc'
        obtain rfl : c = c' := by simpa using hc'
        have grow : Grows t { eventual := t.eventual, letters := t.letters, letter := t.letter, sets := S', cases := pr, first := fs, leaves := l' } :=
          ⟨rfl, rfl, rfl, q3, q5, Ext.push r2, Ext.push r3, Ext.push g1⟩
        have hr1 : t.cases.right.length = t.cases.left.length := hpairs.right
        have eL : nth pr.left t.cases.left.length = q.val := by
          rw [nth_push r2, ite_eq_right (by omega), ite_eq_left rfl]
        have eR : nth pr.right t.cases.left.length = a.val := by
          rw [nth_push r3, ite_eq_right (by omega), ite_eq_left (by omega)]
        have eF : nth fs (t.cases.left.length + 1) = l'.length := by
          rw [nth_push g1, ite_eq_right (by omega), ite_eq_left (by omega)]; simp
        have eF0 : nth fs t.cases.left.length = t.leaves.length := by
          rw [nth_push g1, ite_eq_left (by omega)]; exact hlast
        refine ⟨⟨q2, q4, ok.letters, q6, r1, by first | omega | (simp only []; omega), ?_, ?_, ?_, ?_, ?_⟩, grow, by first | omega | (simp only []; omega), ?_, ?_⟩
        · simp only [hleft]; exact eF
        · intro x hx
          simp only [hleft] at hx ⊢
          rcases Nat.lt_or_ge x t.cases.left.length with hlt | hge
          · rw [(Ext.push r2).nth hlt]; exact lt_of_lt_of_le (ok.case_set x hlt) q3.le
          · rw [show x = t.cases.left.length by omega, eL]; exact lt_of_lt_of_le hq q3.le
        · intro x hx
          simp only [hleft] at hx ⊢
          rcases Nat.lt_or_ge x t.cases.left.length with hlt | hge
          · rw [(Ext.push r3).nth (by omega)]; exact ok.case_letter x hlt
          · rw [show x = t.cases.left.length by omega, eR]; exact ha
        · intro x hx
          simp only [hleft] at hx ⊢
          rcases Nat.lt_or_ge x t.cases.left.length with hlt | hge
          · rw [(Ext.push g1).nth (show x < t.first.length by omega), (Ext.push g1).nth (show x + 1 < t.first.length by omega)]
            have := ok.range x hlt; exact ⟨this.1, by omega⟩
          · rw [show x = t.cases.left.length by omega, eF, eF0]; exact ⟨hll, le_rfl⟩
        · intro x hx
          simp only [hleft] at hx ⊢
          rcases Nat.lt_or_ge x t.cases.left.length with hlt | hge
          · rw [(Ext.push g1).nth (show x < t.first.length by omega), (Ext.push g1).nth (show x + 1 < t.first.length by omega),
              (Ext.push r3).nth (by omega), (Ext.push r2).nth hlt]
            exact (ok.complete x hlt).mono q3 q5 (ok.range x hlt).2 ok.leaves (q3.get (ok.case_set x hlt))
          · rw [show x = t.cases.left.length by omega, eF, eF0, eL, eR]
            intro T h1 h2 h3
            exact q7 hr T h1 h2 (by rw [← q3.get hq]; exact h3)
        · rw [show c.val = t.cases.left.length from hc]; exact eL
        · rw [show c.val = t.cases.left.length from hc]; exact eR
      · simp [WP.uncurry']
  · have hc : c.val < t.cases.left.length := by
      have : c.val ≠ t.cases.left.length := fun h => ‹¬ c = t.cases.left.len› (Vec.us_eq.mpr (by simpa using h))
      omega
    simp only [WP.spec_ok, WP.uncurry', Option.some.injEq]
    rintro _ rfl
    exact ⟨ok, Grows.refl t, hc, c2 hc⟩

end
end kernel.kernel
