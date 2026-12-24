import Proofs.Accept
/-!
Building a counterexample always ends and never panics. Nothing is claimed here
about the trace itself. Replay decides that.
-/
open Aeneas Aeneas.Std Result Spec

attribute [-simp] List.getElem!_eq_getElem?_getD

namespace kernel.kernel

/-- Entries of a path are nodes below `n` and edges below `m`. -/
structure PathOk (n m : ℕ) (path : kernel.Path) : Prop where
  length : path.edge.length = path.from.length
  small : path.from.length ≤ 4000000000
  node : ∀ i < path.from.length, nth path.from i < n
  edge : ∀ i < path.from.length, nth path.edge i < m

theorem PathOk.push {n m : ℕ} {path : kernel.Path} (h : PathOk n m path) {a b : Usize}
    {v w : alloc.vec.Vec Usize} (hv : v.val = path.from.val ++ [a]) (hw : w.val = path.edge.val ++ [b])
    (ha : a.val < n) (hb : b.val < m) (hl : path.from.length < 4000000000) :
    PathOk n m { «from» := v, edge := w } ∧ v.length = path.from.length + 1 := by
  have h0 := h.length
  have l1 : v.length = path.from.length + 1 := by have := congrArg List.length hv; simpa using this
  have l2 : w.length = path.edge.length + 1 := by have := congrArg List.length hw; simpa using this
  refine ⟨⟨by simp only []; omega, by simp only []; omega, fun i hi => ?_, fun i hi => ?_⟩, l1⟩ <;>
    simp only [] at hi ⊢
  · rw [nth_push hv]; split
    · exact h.node i (by assumption)
    · rw [ite_eq_left (by omega)]; exact ha
  · rw [nth_push hw]; split
    · exact h.edge i (by omega)
    · rw [ite_eq_left (by omega)]; exact hb

theorem PathOk.empty (n m : ℕ) :
    PathOk n m { «from» := alloc.vec.Vec.new Usize, edge := alloc.vec.Vec.new Usize } :=
  ⟨rfl, Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem append_reversed_loop_spec {n m : ℕ} (path : kernel.Path) (part : kernel.Path) (i : Usize)
    (h : PathOk n m path) (hp : PathOk n m part) (hi : i.val ≤ part.from.length) :
    append_reversed_loop path part.from part.edge i ⦃ _ r => PathOk n m r ⦄ := by
  have h1 := hp.length
  have h2 := h.length
  unfold append_reversed_loop
  split
  · simp only []
    split
    · simp only [WP.spec_ok, WP.uncurry']; exact h
    · have hl : path.from.length < 4000000000 := by scalar_tac
      step as ⟨j, hj⟩
      step as ⟨a, ha⟩
      step as ⟨v, v1, v2⟩
      step as ⟨b, hb⟩
      step as ⟨w, w1, w2⟩
      exact append_reversed_loop_spec _ part j
        (h.push v1 w1 (by rw [ha]; exact hp.node _ (by omega)) (by rw [hb]; exact hp.edge _ (by omega)) hl).1
        hp (by omega)
  · simp only [WP.spec_ok, WP.uncurry']; exact h
termination_by i.val
decreasing_by scalar_decr_tac

/-- Back pointers of a search forest. -/
structure Forest (n m : ℕ) (via parent : alloc.vec.Vec Usize) : Prop where
  viaLen : via.length = n
  parentLen : parent.length = n
  range : ∀ u < n, nth via u ≤ m ∧ nth parent u < n

theorem trail_loop_spec {n m : ℕ} (via parent : alloc.vec.Vec Usize) (part : kernel.Path) (v : Usize)
    (f : Forest n m via parent) (h : PathOk n m part) (hv : v.val < n) (hn : n ≤ 4000000000) :
    trail_loop via parent part v ⦃ _ r => PathOk n m r ⦄ := by
  have h0 := f.viaLen
  have h1 := f.parentLen
  have h2 := h.length
  obtain ⟨r1, r2⟩ := f.range v.val hv
  unfold trail_loop
  step as ⟨i, hi⟩
  split
  · have hne : i.val ≠ 0 := by
      have := ‹(i != 0#usize) = true›
      rw [bne_iff_ne] at this
      exact fun e => this (Vec.us_eq.mpr e)
    have hi' : i.val = nth via v.val := by rw [hi]
    split
    · simp only [WP.spec_ok, WP.uncurry']; exact h
    · have hl : part.from.length < via.length := by scalar_tac
      step as ⟨u, hu⟩
      have hu' : u.val < n := by rw [hu]; exact r2
      step as ⟨a, a1, a2⟩
      step as ⟨k, hk⟩
      step as ⟨b, b1, b2⟩
      obtain ⟨q1, q2⟩ := h.push a1 b1 hu' (by omega) (by omega)
      exact trail_loop_spec via parent _ u f q1 hu' hn
  · simp only [WP.spec_ok, WP.uncurry']; exact h
termination_by via.length - part.from.length
decreasing_by omega

section
variable {g : Graph} {fair : alloc.vec.Vec Class} {nodes : alloc.vec.Vec Node} {t : Tableau} {p : Product}
  {active : alloc.vec.Vec Bool} {label : alloc.vec.Vec Usize}

/-- A numbered goal or the goal to return to a node. -/
def GoalFine (fair : alloc.vec.Vec Class) (t : Tableau) (goal : Goal) : Prop :=
  GoalOk fair t goal ∨ ∃ v, goal = .Node v

theorem meets_total (ar : Arena g fair nodes t p) (goal : Goal) (u k : Usize) (hg : GoalFine fair t goal)
    (hu : u.val < size p) (hk : k.val < p.dst.length) :
    meets fair t p goal u k ⦃ _ => True ⦄ := by
  rcases hg with hg | ⟨v, rfl⟩
  · exact WP.spec_mono (meets_spec ar goal u k hg hu hk) (fun _ _ => trivial)
  · unfold meets
    simp only []
    step as ⟨x, hx⟩

structure FloodOk (p : Product) (b : Flood) : Prop where
  forest : Forest (size p) p.dst.length b.via b.parent
  small : b.queue.length ≤ size p
  queue : ∀ i < b.queue.length, nth b.queue i < size p

theorem scan_loop_spec (ar : Arena g fair nodes t p) (goal : Goal) (hg : GoalFine fair t goal)
    (ha : active.length = size p) (hl : label.length = size p) («from» u k : Usize) (b : Flood)
    (hu : u.val < size p) (hk : nth p.row u.val ≤ k.val) (hb : FloodOk p b) :
    scan_loop fair t p.pairs p.via p.parent p.row p.dst p.edge p.leaf goal active label «from» u b k
      ⦃ r b' => r.val ≤ p.dst.length ∧ FloodOk p b' ⦄ := by
  have hrl := ar.rows.length
  have hsz := ar.ok.small
  have hes := ar.ok.edges
  have f0 := hb.forest.viaLen
  have f1 := hb.forest.parentLen
  have f2 := hb.small
  unfold scan_loop
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have hi1' : i1.val = nth p.row (u.val + 1) := by rw [hi1, hi]
  split
  · have hlt : k.val < i1.val := by scalar_tac
    have hkd : k.val < p.dst.length := ar.rows.lt_edges hu (by omega)
    step with inside_spec ar.rows ha hl u k hu hk (by omega) as ⟨b1, _⟩
    split
    · step with meets_total ar goal u k hg hu hkd as ⟨b2⟩
      split
      · step as ⟨r, hr⟩
        exact ⟨by omega, hb⟩
      · step as ⟨w, hw⟩
        have hwn : w.val < size p := by rw [hw]; exact ar.ok.dst_lt _ hkd
        split
        · step as ⟨i2, hi2⟩
          split
          · split
            · simp only [WP.spec_ok, WP.uncurry']; exact ⟨Nat.zero_le _, hb⟩
            · have hq : b.queue.length < b.via.length := by scalar_tac
              step as ⟨i5, hi5⟩
              step as ⟨_, back, e1⟩
              step as ⟨_, back1, e2⟩
              step as ⟨q, q1, q2⟩
              subst e1 e2
              refine scan_loop_spec ar goal hg ha hl «from» u i5 _ hu (by omega) ⟨⟨by simpa using f0, by simpa using f1, ?_⟩,
                by simp only []; omega, ?_⟩
              · intro x hx
                simp only []
                rw [nth_set (by omega), nth_set (by omega)]
                obtain ⟨r1, r2⟩ := hb.forest.range x hx
                constructor <;> split <;> omega
              · intro x hx
                simp only [] at hx ⊢
                rw [nth_push q1]; split
                · exact hb.queue x (by assumption)
                · rw [ite_eq_left (by omega)]; exact hwn
          · step as ⟨k1, hk1⟩
            exact scan_loop_spec ar goal hg ha hl «from» u k1 b hu (by omega) hb
        · step as ⟨k1, hk1⟩
          exact scan_loop_spec ar goal hg ha hl «from» u k1 b hu (by omega) hb
    · step as ⟨k1, hk1⟩
      exact scan_loop_spec ar goal hg ha hl «from» u k1 b hu (by omega) hb
  · simp only [WP.spec_ok, WP.uncurry']; exact ⟨Nat.zero_le _, hb⟩
termination_by nth p.row (u.val + 1) - k.val
decreasing_by all_goals (have : (1#usize).val = 1 := rfl); omega

theorem scan_spec (ar : Arena g fair nodes t p) (goal : Goal) (hg : GoalFine fair t goal)
    (ha : active.length = size p) (hl : label.length = size p) («from» u : Usize) (b : Flood)
    (hu : u.val < size p) (hb : FloodOk p b) :
    scan fair t p goal active label «from» u b ⦃ r b' => r.val ≤ p.dst.length ∧ FloodOk p b' ⦄ := by
  have hrl := ar.rows.length
  unfold scan
  step as ⟨k, hk⟩
  exact scan_loop_spec ar goal hg ha hl «from» u k b hu (by rw [hk]) hb

theorem extend_loop_spec {P : Type _} {inst : Poll P} (ans : Answers inst) (ar : Arena g fair nodes t p)
    (goal : Goal) (hg : GoalFine fair t goal) (ha : active.length = size p) (hl : label.length = size p)
    («from» : Usize) (hf : «from».val < size p) (path : kernel.Path) (hp : PathOk (size p) p.dst.length path)
    (poll : P) (b : Flood) (i : Usize) (hb : FloodOk p b) :
    extend_loop inst fair t p goal active label «from» path poll b i ⦃ o path' _ =>
      PathOk (size p) p.dst.length path' ∧ ∀ v, o = some v → v.val < size p ⦄ := by
  have hsz := ar.ok.small
  have hes := ar.ok.edges
  have hq := hb.small
  unfold extend_loop
  simp only []
  split
  · have hlt : i.val < b.queue.length := by scalar_tac
    step with poll_spec' ans poll as ⟨go, poll1⟩
    split
    · step as ⟨u, hu⟩
      have hun : u.val < size p := by rw [hu]; exact hb.queue _ hlt
      step with scan_spec ar goal hg ha hl «from» u b hun hb as ⟨k, b2, k1, k2⟩
      split
      · have hne : k.val ≠ 0 := by
          have := ‹(k != 0#usize) = true›
          rw [bne_iff_ne] at this
          exact fun e => this (Vec.us_eq.mpr e)
        step as ⟨v, v1, v2⟩
        step as ⟨j, hj⟩
        step as ⟨w, w1, w2⟩
        have one := (PathOk.empty (size p) p.dst.length).push (a := u) (b := j) v1 w1 hun (by omega) (by simp)
        step with trail_loop_spec (n := size p) (m := p.dst.length) b2.via b2.parent _ u k2.forest one.1 hun hsz
          as ⟨ok1, part, h1⟩
        split
        · unfold append_reversed
          step with append_reversed_loop_spec path part part.from.len hp h1 (by simp) as ⟨ok2, path1, h2⟩
          split
          · step as ⟨x, hx⟩
            refine ⟨h2, ?_⟩
            intro y hy
            obtain rfl : x = y := by simpa using hy
            rw [hx]; exact ar.ok.dst_lt _ (by omega)
          · simp only [WP.spec_ok, WP.uncurry']; exact ⟨h2, by simp⟩
        · simp only [WP.spec_ok, WP.uncurry']; exact ⟨hp, by simp⟩
      · step as ⟨i1, hi1⟩
        exact extend_loop_spec ans ar goal hg ha hl «from» hf path hp poll1 b2 i1 k2
    · simp only [WP.spec_ok, WP.uncurry']; exact ⟨hp, by simp⟩
  · simp only [WP.spec_ok, WP.uncurry']
    exact ⟨hp, by rintro _ ⟨⟩; exact hf⟩
termination_by size p - i.val
decreasing_by (have : (1#usize).val = 1 := rfl); omega

theorem extend_spec {P : Type _} {inst : Poll P} (ans : Answers inst) (ar : Arena g fair nodes t p)
    (goal : Goal) (hg : GoalFine fair t goal) (ha : active.length = size p) (hl : label.length = size p)
    («from» : Usize) (hf : «from».val < size p) (path : kernel.Path) (hp : PathOk (size p) p.dst.length path) (poll : P) :
    extend inst fair t p goal active label «from» path poll ⦃ o path' _ =>
      PathOk (size p) p.dst.length path' ∧ ∀ v, o = some v → v.val < size p ⦄ := by
  unfold extend
  simp only []
  step as ⟨z, z1, z2⟩
  step as ⟨q, q1, q2⟩
  have hz : ∀ x, nth z x = 0 := by
    intro x; rw [nth, z1, Vec.getElem!_replicate]; split <;> rfl
  have hzl : z.length = size p := by rw [z2]; simpa using ha
  have hq1 : q.length = 1 := q2
  refine extend_loop_spec ans ar goal hg ha hl «from» hf path hp poll _ 0#usize ⟨⟨hzl, hzl, fun x hx => ?_⟩,
    by simp only []; omega, fun x hx => ?_⟩
  · simp only [hz]; omega
  · simp only [] at hx ⊢
    rw [show x = 0 by omega, nth, q1]; exact hf

theorem already_loop_spec (ar : Arena g fair nodes t p) (goal : Goal) (hg : GoalFine fair t goal)
    (path : kernel.Path) (hp : PathOk (size p) p.dst.length path) (i : Usize) :
    already_loop fair t p goal path i ⦃ _ => True ⦄ := by
  have h1 := hp.length
  unfold already_loop
  simp only []
  split
  · have hlt : i.val < path.edge.length := by scalar_tac
    step as ⟨u, hu⟩
    step as ⟨k, hk⟩
    step with meets_total ar goal u k hg (by rw [hu]; exact hp.node _ (by omega)) (by rw [hk]; exact hp.edge _ (by omega))
      as ⟨b⟩
    split
    · simp
    · step as ⟨j, hj⟩
      exact already_loop_spec ar goal hg path hp j
  · simp
termination_by path.edge.length - i.val
decreasing_by scalar_decr_tac

theorem tour_loop_spec {P : Type _} {inst : Poll P} (ans : Answers inst) (ar : Arena g fair nodes t p)
    (ha : active.length = size p) (hl : label.length = size p) (start : Usize) (hs : start.val < size p)
    (poll : P) (path : kernel.Path) (hp : PathOk (size p) p.dst.length path) (at' : Usize) (hat : at'.val < size p)
    (goals i : Usize) (hgs : goals.val = 1 + fair.length + t.eventual.length) :
    tour_loop inst fair t.eventual t.letters t.letter t.sets t.cases t.first t.leaves p active label start poll
      path at' goals i ⦃ o _ => ∀ r, o = some r → PathOk (size p) p.dst.length r ⦄ := by
  unfold tour_loop
  split
  · have hlt : i.val < goals.val := by scalar_tac
    step with goal_spec (fair := fair) (t := t) i (by omega) as ⟨gl, hgl⟩
    step with relevant_spec (fair := fair) (t := t) gl hgl as ⟨b, hb⟩
    split
    · step with already_loop_spec ar gl (Or.inl hgl) path hp 0#usize as ⟨b1⟩
      split
      · step as ⟨i1, hi1⟩
        exact tour_loop_spec ans ar ha hl start hs poll path hp at' hat goals i1 hgs
      · step with extend_spec ans ar gl (Or.inl hgl) ha hl at' hat path hp poll as ⟨o, path1, poll1, h1, h2⟩
        cases o with
        | none => simp
        | some v =>
          simp only []
          step as ⟨i1, hi1⟩
          exact tour_loop_spec ans ar ha hl start hs poll1 path1 h1 v (h2 v rfl) goals i1 hgs
    · step as ⟨i1, hi1⟩
      exact tour_loop_spec ans ar ha hl start hs poll path hp at' hat goals i1 hgs
  · split
    · step with extend_spec ans ar (.Node start) (Or.inr ⟨_, rfl⟩) ha hl at' hat path hp poll
        as ⟨o, path1, poll1, h1, h2⟩
      cases o with
      | none => simp
      | some v =>
        simp only [WP.spec_ok, WP.uncurry', Option.some.injEq]
        rintro _ rfl; exact h1
    · simp only [WP.spec_ok, WP.uncurry', Option.some.injEq]
      rintro _ rfl; exact hp
termination_by goals.val - i.val
decreasing_by all_goals (have : (1#usize).val = 1 := rfl); omega

theorem project_loop_spec (gok : GraphOk g) (ar : Arena g fair nodes t p) (path : kernel.Path)
    (hp : PathOk (size p) p.dst.length path) (out : alloc.vec.Vec (Usize × Usize)) (i : Usize)
    (ho : out.length = i.val) :
    project_loop g p path out i ⦃ _ => True ⦄ := by
  have h1 := hp.length
  have h2 := hp.small
  have h3 := ar.ok.edge
  have h4 : size p = p.pairs.left.length := rfl
  have h5 := gok.rows.length
  unfold project_loop
  simp only []
  split
  · have hlt : i.val < path.edge.length := by scalar_tac
    step as ⟨u, hu⟩
    have hun : u.val < size p := by rw [hu]; exact hp.node _ (by omega)
    step as ⟨s, hs⟩
    have hsn : s.val < states g := by rw [hs]; exact ar.ok.state_lt _ hun
    step as ⟨x, hx⟩
    have hxn : x.val < p.dst.length := by rw [hx]; exact hp.edge _ (by omega)
    step as ⟨e, he⟩
    step as ⟨r, hr⟩
    simp only [lift]
    step as ⟨out1, o1, o2⟩
    step as ⟨j, hj⟩
    exact project_loop_spec gok ar path hp out1 j (by omega)
  · simp
termination_by path.edge.length - i.val
decreasing_by scalar_decr_tac

theorem witness_spec {P : Type _} {inst : Poll P} (ans : Answers inst) (gok : GraphOk g)
    (ar : Arena g fair nodes t p) (tr : Tree p p.dst.length) (ha : active.length = size p)
    (hl : label.length = size p) (u : Usize) (hu : u.val < size p) (poll : P) :
    witness inst g fair t p active label u poll ⦃ _ _ => True ⦄ := by
  have hsz := ar.ok.small
  have h4 : size p = p.pairs.left.length := rfl
  unfold witness
  step with trail_loop_spec (n := size p) (m := p.dst.length) p.via p.parent _ u
    ⟨ar.ok.via, ar.ok.parent, tr⟩ (PathOk.empty _ _) hu hsz as ⟨b, part, h1⟩
  split
  · unfold append_reversed
    step with append_reversed_loop_spec _ part part.from.len (PathOk.empty (size p) p.dst.length) h1 (by simp)
      as ⟨b1, pre, h2⟩
    split
    · unfold tour
      simp only []
      have c1 := ar.classes.1
      have c2 := ar.eventual
      have c3 := ar.small
      step as ⟨i1, hi1⟩
      step as ⟨goals, hgs⟩
      step with tour_loop_spec ans ar ha hl u hu poll _ (PathOk.empty _ _) u hu goals 0#usize
        (by rw [hgs, hi1]; simp) as ⟨o, poll1, h3⟩
      cases o with
      | none => simp
      | some cycle =>
        have h4' := h3 cycle rfl
        simp only []
        have key : (if pre.from.len > 0#usize then do
              let i1 ← pre.from.index_usize 0#usize
              p.pairs.left.index_usize i1
            else p.pairs.left.index_usize u) ⦃ _ => True ⦄ := by
          split
          · have : 0 < pre.from.length := by scalar_tac
            step as ⟨x, hx⟩
            have : x.val < size p := by rw [hx]; exact h2.node 0 this
            step
          · step
        step with key as ⟨s⟩
        step with project_loop_spec gok ar pre h2 (alloc.vec.Vec.new (Usize × Usize)) 0#usize rfl as ⟨v⟩
        step with project_loop_spec gok ar cycle h4' (alloc.vec.Vec.new (Usize × Usize)) 0#usize rfl as ⟨v1⟩
    · simp
  · simp

end
end kernel.kernel
