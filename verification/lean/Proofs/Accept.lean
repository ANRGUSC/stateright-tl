import Proofs.Product
import Proofs.Violated
/-!
A fair run that violates the formula is an infinite path of the product. Fairness
pruning keeps every node that this path visits infinitely often, so the search
cannot end with nothing left.
-/
open Aeneas Aeneas.Std Result Spec

attribute [-simp] List.getElem!_eq_getElem?_getD

namespace kernel.kernel

/-! ### From a run to a path of the product -/

/-- Truth now and next along a solution of the semantic equations. -/
def momentAt (V : ℕ → ℕ → Prop) (i : ℕ) : Moment := ⟨fun n => V n i, fun n => V n (i + 1)⟩

theorem until_unfold {A B : ℕ → Prop} {t : ℕ} :
    (∃ j, t ≤ j ∧ B j ∧ ∀ k, t ≤ k → k < j → A k) ↔
      B t ∨ (A t ∧ ∃ j, t + 1 ≤ j ∧ B j ∧ ∀ k, t + 1 ≤ k → k < j → A k) := by
  constructor
  · rintro ⟨j, h1, h2, h3⟩
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact Or.inl h2
    · exact Or.inr ⟨h3 t le_rfl hlt, j, hlt, h2, fun k hk => h3 k (by omega)⟩
  · rintro (h | ⟨h1, j, h2, h3, h4⟩)
    · exact ⟨t, le_rfl, h, fun k _ _ => by omega⟩
    · refine ⟨j, by omega, h3, fun k hk hk' => ?_⟩
      rcases Nat.eq_or_lt_of_le hk with rfl | hlt
      · exact h1
      · exact h4 k hlt hk'

theorem release_unfold {A B : ℕ → Prop} {t : ℕ} :
    (∀ j, t ≤ j → B j ∨ ∃ k, t ≤ k ∧ k < j ∧ A k) ↔
      B t ∧ (A t ∨ ∀ j, t + 1 ≤ j → B j ∨ ∃ k, t + 1 ≤ k ∧ k < j ∧ A k) := by
  have := until_unfold (A := fun k => ¬ A k) (B := fun k => ¬ B k) (t := t)
  have h := not_congr this
  push Not at h
  constructor
  · intro hh
    have h1 := h.mp (fun j hj hb => (hh j hj).resolve_left hb)
    refine ⟨h1.1, ?_⟩
    by_cases ha : A t
    · exact Or.inl ha
    · exact Or.inr (fun j hj => by
        by_cases hb : B j
        · exact Or.inl hb
        · exact Or.inr (h1.2 ha j hj hb))
  · rintro ⟨h1, h2⟩ j hj
    by_cases hb : B j
    · exact Or.inl hb
    · refine Or.inr (h.mpr ⟨h1, fun ha j hj hb => ?_⟩ j hj hb)
      exact ((h2.resolve_left ha) j hj).resolve_left hb

theorem sem_local {nodes : alloc.vec.Vec Node} {A V : ℕ → ℕ → Prop} (sem : Sem nodes.val A V) (t : ℕ) :
    Local nodes (momentAt V t) := by
  intro i hi
  have h := sem i hi
  revert h
  cases nodes.val[i]! <;> simp only [SemAt, LocalAt, momentAt] <;> intro h
  · trivial
  · trivial
  · exact h t
  · exact h t
  · exact h t
  · exact h t
  · rw [h t, h (t + 1)]; exact until_unfold
  · rw [h t, h (t + 1)]; exact release_unfold

theorem sem_edge {g : Graph} {f : Formula} {ρ : ℕ → Step} {V : ℕ → ℕ → Prop}
    (sem : Sem f.nodes.val (atomsAlong g f ρ) V) (t : ℕ) :
    OnEdge f (edgeOf g (ρ t)) (fun n => V n t) := by
  intro i hi
  have h := sem i hi t
  revert h
  cases f.nodes.val[i]! <;> simp only [SemAt, EdgeAt] <;> intro h <;> first | exact h | trivial

/-- An unmet eventuality is met later. -/
theorem unmet_ends {nodes : alloc.vec.Vec Node} {A V : ℕ → ℕ → Prop} (sem : Sem nodes.val A V) {n : ℕ}
    (hn : n < nodes.length) (t : ℕ) : ∃ j, t ≤ j ∧ ¬ Unmet (momentAt V j) n nodes.val[n]! := by
  by_contra hcon
  push Not at hcon
  have h := sem n hn t
  revert h hcon
  cases nodes.val[n]! <;> simp only [SemAt, Unmet, momentAt] <;> intro hcon h
  case Until a b =>
    obtain ⟨j, h1, h2, _⟩ := h.mp (hcon t le_rfl).1
    exact (hcon j h1).2 h2
  case Release a b =>
    exact (hcon t le_rfl).1 (h.mpr (fun j hj => Or.inl (hcon j hj).2))
  all_goals exact hcon t le_rfl

/-- An infinite path of the product that follows a run. `u` gives the nodes and
`x` the edges. -/
structure Follows (g : Graph) (f : Formula) (t : Tableau) (p : Product) (V : ℕ → ℕ → Prop)
    (ρ : ℕ → Step) (u x : ℕ → ℕ) : Prop where
  lt : ∀ i, u i < size p
  state : ∀ i, stateOf p (u i) = (ρ i).1
  edge : ∀ i, nth p.row (u i) ≤ x i ∧ x i < nth p.row (u i + 1)
  graph_edge : ∀ i, nth p.edge (x i) = edgeOf g (ρ i)
  next : ∀ i, u (i + 1) = nth p.dst (x i)
  defer : ∀ i, ∀ n < f.nodes.length, bit (t.leaves.val[nth p.leaf (x i)]!).defer n →
    Unmet (momentAt V i) n f.nodes.val[n]!

theorem exists_follows {g : Graph} {f : Formula} {t : Tableau} {p : Product} {q : ℕ}
    (cl : Closed g f t p q) {ρ : ℕ → Step} {V : ℕ → ℕ → Prop} (run : RunOf g ρ)
    (sem : Sem f.nodes.val (atomsAlong g f ρ) V)
    (hq : Compat t.sets.items.val[q]! (fun n => V n 0)) :
    ∃ u x, Follows g f t p V ρ u x := by
  let At := fun (i v : ℕ) => v < size p ∧ stateOf p v = (ρ i).1 ∧
    Compat t.sets.items.val[setOf p v]! (fun n => V n i)
  have start : ∃ v, At 0 v := by
    obtain ⟨j, hj, hr⟩ := run.1
    obtain ⟨v, v1, v2, v3⟩ := cl.roots j hj
    exact ⟨v, v1, by rw [v2, hr], by rw [v3]; exact hq⟩
  have step : ∀ i v, At i v → ∃ x, (nth p.row v ≤ x ∧ x < nth p.row (v + 1)) ∧
      nth p.edge x = edgeOf g (ρ i) ∧ (∀ n < f.nodes.length, bit (t.leaves.val[nth p.leaf x]!).defer n →
        Unmet (momentAt V i) n f.nodes.val[n]!) ∧ At (i + 1) (nth p.dst x) := by
    rintro i v ⟨h1, h2, h3⟩
    obtain ⟨⟨s1, s2⟩, s3⟩ := run.2 i
    have heE : edgeOf g (ρ i) < g.dst.length := cl.setting.graph.edge_lt ⟨s1, s2⟩
    obtain ⟨c, c1, c2, c3, c4⟩ := cl.covered v h1 (edgeOf g (ρ i)) (by rw [h2]; simp only [edgeOf]; omega)
      (by rw [h2]; simp only [edgeOf]; omega)
    have comp := cl.setting.tab.complete c c1
    rw [c2, c3] at comp
    have letter := (cl.setting.letters.edge _ heE).2.right _ (sem_edge sem i)
    obtain ⟨k, k1, k2, k3⟩ := comp (momentAt V i) (sem_local sem i) letter h3
    obtain ⟨x, x1, x2, x3, x4, x5, x6, x7⟩ := c4 k k1 k2
    refine ⟨x, ⟨x1, x2⟩, x4, fun n hn hd => k3.defer n hn (by rwa [x5] at hd), cl.ok.dst_lt x x3, ?_, ?_⟩
    · rw [x6, s3]
    · rw [x7]; exact k3.next
  choose! nxt hnxt using step
  obtain ⟨v0, hv0⟩ := start
  let u : ℕ → ℕ := fun i => Nat.rec v0 (fun i v => nth p.dst (nxt i v)) i
  have hu : ∀ i, At i (u i) := by
    intro i
    induction i with
    | zero => exact hv0
    | succ i ih => exact (hnxt i (u i) ih).2.2.2
  exact ⟨u, fun i => nxt i (u i), fun i => (hu i).1, fun i => (hu i).2.1, fun i => (hnxt i _ (hu i)).1,
    fun i => (hnxt i _ (hu i)).2.1, fun i => rfl, fun i => (hnxt i _ (hu i)).2.2.1⟩

/-! ### Goals -/

/-- Goals that the search numbers. `Node` is only used to close a cycle. -/
def GoalOk (fair : alloc.vec.Vec Class) (t : Tableau) : Goal → Prop
  | .Step => True
  | .Class j => j.val < fair.length
  | .Until i => i.val < t.eventual.length
  | .Node _ => False

/-- Meaning of `meets`. -/
def Meets (fair : alloc.vec.Vec Class) (t : Tableau) (p : Product) (goal : Goal) (u k : ℕ) : Prop :=
  match goal with
  | .Step => True
  | .Class j => bit (fair.val[j.val]!).taken (nth p.edge k) ∨
      ((fair.val[j.val]!).strong = false ∧ ¬ bit (fair.val[j.val]!).enabled (stateOf p u))
  | .Until i => ¬ bit (t.leaves.val[nth p.leaf k]!).defer i.val
  | .Node v => nth p.dst k = v.val

/-- Meaning of `leaves_node`. -/
def Avoids (fair : alloc.vec.Vec Class) (p : Product) (goal : Goal) (u : ℕ) : Prop :=
  match goal with
  | .Class j => (fair.val[j.val]!).strong = true → bit (fair.val[j.val]!).enabled (stateOf p u)
  | _ => True

/-- Meaning of `relevant`. -/
def Relevant (t : Tableau) : Goal → Prop
  | .Until i => bit t.eventual i.val
  | _ => True

/-- Everything the acceptance search relies on. -/
structure Arena (g : Graph) (fair : alloc.vec.Vec Class) (nodes : alloc.vec.Vec Node) (t : Tableau)
    (p : Product) : Prop where
  classes : ClassesOk fair (states g) g.dst.length
  ok : ProdOk g t p
  rows : RowsOk p.row p.dst (size p)
  leaves : LeavesOk nodes.length t.sets t.leaves
  eventual : t.eventual.length = nodes.length
  small : nodes.length ≤ 1000000000

section
variable {g : Graph} {fair : alloc.vec.Vec Class} {nodes : alloc.vec.Vec Node} {t : Tableau} {p : Product}

@[step]
theorem goal_spec (i : Usize) (h : i.val < 1 + fair.length + t.eventual.length) :
    goal fair i ⦃ r => GoalOk fair t r ⦄ := by
  unfold goal
  split
  · simp [GoalOk]
  · have h0 : i.val ≠ 0 := fun e => ‹¬ i = 0#usize› (Vec.us_eq.mpr e)
    step as ⟨j, hj⟩
    split
    · simp only [WP.spec_ok, GoalOk]; scalar_tac
    · step as ⟨k, hk⟩
      simp only [GoalOk]; scalar_tac

@[step]
theorem meets_spec (ar : Arena g fair nodes t p) (goal : Goal) (u k : Usize) (hg : GoalOk fair t goal)
    (hu : u.val < size p) (hk : k.val < p.dst.length) :
    meets fair t p goal u k ⦃ b => (b = true ↔ Meets fair t p goal u.val k.val) ⦄ := by
  have hsp : size p = p.pairs.left.length := rfl
  have h1 := ar.ok.edge
  have h2 := ar.ok.leaf
  unfold meets
  cases goal <;> simp only [GoalOk, Meets] at hg ⊢
  case Step => simp
  case Class j =>
    obtain ⟨c1, c2⟩ := ar.classes.2 j.val hg
    step as ⟨c, hc⟩
    rw [← hc] at c1 c2 ⊢
    have := ar.ok.edge_lt k.val hk
    have := ar.ok.state_lt u.val hu
    step as ⟨e, he⟩
    step as ⟨b, hb⟩
    have hb' : b = true ↔ bit c.taken (nth p.edge k.val) := by rw [bit, hb, he]
    split
    · simp only [WP.spec_ok, true_iff]; exact Or.inl (hb'.mp (by assumption))
    · have hnt : ¬ bit c.taken (nth p.edge k.val) := fun h => absurd (hb'.mpr h) (by assumption)
      split
      · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
        rintro (h | ⟨h, _⟩)
        · exact hnt h
        · exact absurd (by assumption : c.strong = true) (by rw [h]; exact Bool.false_ne_true)
      · step as ⟨s, hs⟩
        step as ⟨b1, hb1⟩
        have hb1' : b1 = true ↔ bit c.enabled (stateOf p u.val) := by rw [bit, hb1, hs]
        have hns : c.strong = false := by simpa using ‹¬ c.strong = true›
        rw [← hb1']
        cases b1 <;> simp [hnt, hns]
  case Until i =>
    obtain ⟨l1, l2⟩ := ar.leaves _ (ar.ok.leaf_lt k.val hk)
    have := ar.ok.leaf_lt k.val hk
    have := ar.eventual
    step as ⟨x, hx⟩
    step as ⟨l, hl⟩
    have hl' : l = t.leaves.val[nth p.leaf k.val]! := by rw [hl, hx]
    rw [← hl'] at l2 ⊢
    step as ⟨b, hb⟩
    rw [bit, hb]; simp

@[step]
theorem leaves_node_spec (ar : Arena g fair nodes t p) (goal : Goal) (u : Usize) (hg : GoalOk fair t goal)
    (hu : u.val < size p) :
    leaves_node fair p goal u ⦃ b => (b = true ↔ Avoids fair p goal u.val) ⦄ := by
  have hsp : size p = p.pairs.left.length := rfl
  unfold leaves_node
  cases goal <;> simp only [GoalOk, Avoids] at hg ⊢
  case Class j =>
    obtain ⟨c1, c2⟩ := ar.classes.2 j.val hg
    step as ⟨c, hc⟩
    rw [← hc] at c1 c2 ⊢
    have := ar.ok.state_lt u.val hu
    split
    · step as ⟨s, hs⟩
      step as ⟨b, hb⟩
      have hst : c.strong = true := by assumption
      rw [hb, hs]; exact ⟨fun h _ => h, fun h => h hst⟩
    · simp only [WP.spec_ok, true_iff]
      intro h; exact absurd h (by assumption)
  all_goals simp

@[step]
theorem relevant_spec (goal : Goal) (hg : GoalOk fair t goal) :
    relevant t goal ⦃ b => (b = true ↔ Relevant t goal) ⦄ := by
  unfold relevant
  cases goal <;> simp only [GoalOk, Relevant] at hg ⊢
  case Until i => step as ⟨b, hb⟩; rw [bit, hb]
  all_goals simp

/-! ### Judging components -/

/-- An edge inside the component of its source. -/
def Inner (p : Product) (active : alloc.vec.Vec Bool) (label : alloc.vec.Vec Usize) (u k : ℕ) : Prop :=
  nth p.row u ≤ k ∧ k < nth p.row (u + 1) ∧ bit active (nth p.dst k) ∧ nth label (nth p.dst k) = nth label u

variable {active : alloc.vec.Vec Bool} {label : alloc.vec.Vec Usize}

@[step]
theorem inside_spec (rows : RowsOk p.row p.dst (size p)) (ha : active.length = size p)
    (hl : label.length = size p) (u k : Usize)
    (hu : u.val < size p) (hk : nth p.row u.val ≤ k.val) (hk' : k.val < nth p.row (u.val + 1)) :
    inside p active label u k ⦃ b => (b = true ↔ Inner p active label u.val k.val) ⦄ := by
  have h1 := rows.lt_edges hu hk'
  have h2 := rows.target _ h1
  unfold inside
  step as ⟨w, hw⟩
  have hw' : w.val = nth p.dst k.val := by rw [hw]
  step as ⟨b, hb⟩
  split
  · step as ⟨a, ha'⟩
    step as ⟨c, hc⟩
    rw [decide_eq_true_eq, Vec.us_eq, ha', hc]
    have : bit active w.val := by rw [bit, ← hb]; assumption
    unfold Inner
    rw [← hw']
    exact ⟨fun h => ⟨hk, hk', this, h⟩, fun h => h.2.2.2⟩
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨_, _, h, _⟩
    rw [← hw', bit, ← hb] at h; exact absurd h (by assumption)

theorem meets_from_loop_spec (ar : Arena g fair nodes t p) (goal : Goal) (hg : GoalOk fair t goal)
    (ha : active.length = size p) (hl : label.length = size p) (u k : Usize) (hu : u.val < size p)
    (hk : nth p.row u.val ≤ k.val) :
    meets_from_loop fair t p.pairs p.via p.parent p.row p.dst p.edge p.leaf goal active label u k
      ⦃ b => (b = true ↔ ∃ x, k.val ≤ x ∧ Inner p active label u.val x ∧ Meets fair t p goal u.val x) ⦄ := by
  have hrl := ar.rows.length
  unfold meets_from_loop
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have hi1' : i1.val = nth p.row (u.val + 1) := by rw [hi1, hi]
  split
  · have hlt : k.val < i1.val := by scalar_tac
    have later : ∀ {k1 : Usize}, k1.val = k.val + 1 → ¬ (Inner p active label u.val k.val ∧ Meets fair t p goal u.val k.val) →
        ((∃ x, k1.val ≤ x ∧ Inner p active label u.val x ∧ Meets fair t p goal u.val x) ↔
          ∃ x, k.val ≤ x ∧ Inner p active label u.val x ∧ Meets fair t p goal u.val x) := by
      intro k1 h1 h2
      constructor
      · rintro ⟨x, a, b⟩; exact ⟨x, by omega, b⟩
      · rintro ⟨x, a, b⟩
        have : x ≠ k.val := by rintro rfl; exact h2 b
        exact ⟨x, by omega, b⟩
    step with inside_spec ar.rows ha hl u k hu hk (by omega) as ⟨b, hb⟩
    split
    · have hin := hb.mp (by assumption)
      step with meets_spec ar goal u k hg hu (ar.rows.lt_edges hu (by omega)) as ⟨b1, hb1⟩
      split
      · simp only [WP.spec_ok, true_iff]; exact ⟨k.val, le_rfl, hin, hb1.mp (by assumption)⟩
      · step as ⟨k1, hk1⟩
        rw [← later hk1 (fun h => absurd (hb1.mpr h.2) (by assumption))]
        exact meets_from_loop_spec ar goal hg ha hl u k1 hu (by omega)
    · step as ⟨k1, hk1⟩
      rw [← later hk1 (fun h => absurd (hb.mpr h.1) (by assumption))]
      exact meets_from_loop_spec ar goal hg ha hl u k1 hu (by omega)
  · have : i1.val ≤ k.val := by scalar_tac
    simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨x, a, ⟨_, b, _⟩, _⟩; omega
termination_by nth p.row (u.val + 1) - k.val
decreasing_by all_goals (have : (1#usize).val = 1 := rfl); omega

@[step]
theorem meets_from_spec (ar : Arena g fair nodes t p) (goal : Goal) (hg : GoalOk fair t goal)
    (ha : active.length = size p) (hl : label.length = size p) (u : Usize) (hu : u.val < size p) :
    meets_from fair t p goal active label u ⦃ b => (b = true ↔
      ∃ x, Inner p active label u.val x ∧ Meets fair t p goal u.val x) ⦄ := by
  have hrl := ar.rows.length
  unfold meets_from
  step as ⟨k, hk⟩
  have hk' : k.val = nth p.row u.val := by rw [hk]
  refine WP.spec_mono (meets_from_loop_spec ar goal hg ha hl u k hu (by omega)) ?_
  intro b hb
  rw [hb]
  exact ⟨fun ⟨x, _, h⟩ => ⟨x, h⟩, fun ⟨x, h⟩ => ⟨x, by have := h.1.1; omega, h⟩⟩

/-- `found` marks the components with an inner edge that meets the goal. -/
structure Found (fair : alloc.vec.Vec Class) (t : Tableau) (p : Product) (active : alloc.vec.Vec Bool)
    (label : alloc.vec.Vec Usize) (goal : Goal) (found : alloc.vec.Vec Bool) : Prop where
  length : found.length = size p
  iff : ∀ c, bit found c ↔ ∃ u < size p, bit active u ∧ nth label u = c ∧
    ∃ k, Inner p active label u k ∧ Meets fair t p goal u k

theorem bit_set_true {v : alloc.vec.Vec Bool} {i : Usize} {j : ℕ} (h : i.val < v.length) :
    bit (v.set i true) j ↔ j = i.val ∨ bit v j := by
  rw [bit_set h]; split <;> simp [*]

theorem met_loop_spec {P : Type _} {inst : Poll P} (ans : Answers inst) (ar : Arena g fair nodes t p)
    (goal : Goal) (hg : GoalOk fair t goal) (ha : active.length = size p) (hl : label.length = size p)
    (hll : ∀ u < size p, bit active u → nth label u < size p) (poll : P) (n : Usize) (hn : n.val = size p)
    (found : alloc.vec.Vec Bool) (u : Usize) (hu : u.val ≤ size p) (hf : found.length = size p)
    (inv : ∀ c, bit found c ↔ ∃ v < u.val, bit active v ∧ nth label v = c ∧
      ∃ k, Inner p active label v k ∧ Meets fair t p goal v k) :
    met_loop inst fair t p goal active label poll n found u ⦃ o _ => ∀ r, o = some r →
      Found fair t p active label goal r ⦄ := by
  unfold met_loop
  split
  · have hlt : u.val < size p := by scalar_tac
    step with poll_spec' ans poll as ⟨b, poll1⟩
    split
    · step as ⟨b1, hb1⟩
      -- one node
      have key : (if b1 then do
            let c ← label.index_usize u
            let b2 ← found.index_usize c
            if b2 then Result.ok (poll1, found)
            else do
              let b3 ← meets_from fair t p goal active label u
              let v ← if b3 then do
                  let (_, back) ← found.index_mut_usize c
                  Result.ok (back true)
                else Result.ok found
              Result.ok (poll1, v)
          else Result.ok (poll1, found)) ⦃ _ f => f.length = size p ∧
            ∀ c, bit f c ↔ bit found c ∨ (bit active u.val ∧ nth label u.val = c ∧
              ∃ k, Inner p active label u.val k ∧ Meets fair t p goal u.val k) ⦄ := by
        split
        · have hact : bit active u.val := by rw [bit, ← hb1]; assumption
          have hlu := hll _ hlt hact
          step as ⟨c, hc⟩
          have hc' : c.val = nth label u.val := by rw [hc]
          step as ⟨b2, hb2⟩
          split
          · have hfc : bit found c.val := by rw [bit, ← hb2]; assumption
            simp only [WP.spec_ok, WP.uncurry']
            refine ⟨hf, fun d => ⟨Or.inl, ?_⟩⟩
            rintro (h | ⟨_, h, _⟩)
            · exact h
            · rw [← h, ← hc']; exact hfc
          · step with meets_from_spec ar goal hg ha hl u hlt as ⟨b3, hb3⟩
            have key2 : (if b3 then do
                let (_, back) ← found.index_mut_usize c
                Result.ok (back true)
              else Result.ok found) ⦃ v => v.length = size p ∧
                ∀ d, bit v d ↔ (b3 = true ∧ d = c.val) ∨ bit found d ⦄ := by
              split
              · step as ⟨_, back, hback⟩
                subst hback
                refine ⟨by simpa using hf, fun d => ?_⟩
                rw [bit_set_true (by omega)]
                exact ⟨fun h => h.imp (fun h => ⟨by assumption, h⟩) id, fun h => h.imp (fun h => h.2) id⟩
              · simp only [WP.spec_ok]
                exact ⟨hf, fun d => ⟨Or.inr, fun h => h.resolve_left (fun h => absurd h.1 (by assumption))⟩⟩
            step with key2 as ⟨v, v1, v2⟩
            refine ⟨v1, fun d => ?_⟩
            rw [v2, hb3]
            constructor
            · rintro (⟨h1, h2⟩ | h)
              · exact Or.inr ⟨hact, by rw [h2, hc'], h1⟩
              · exact Or.inl h
            · rintro (h | ⟨_, h1, h2⟩)
              · exact Or.inr h
              · exact Or.inl ⟨h2, by rw [← h1, hc']⟩
        · have hact : ¬ bit active u.val := by rw [bit, ← hb1]; assumption
          simp only [WP.spec_ok, WP.uncurry']
          exact ⟨hf, fun d => ⟨Or.inl, fun h => h.resolve_right (fun h => hact h.1)⟩⟩
      step with key as ⟨poll2, f1, f2, f3⟩
      step as ⟨u1, hu1⟩
      refine met_loop_spec ans ar goal hg ha hl hll poll2 n hn f1 u1 (by omega) f2 (fun c => ?_)
      rw [f3, inv]
      constructor
      · rintro (⟨v, v1, v2⟩ | h)
        · exact ⟨v, by omega, v2⟩
        · exact ⟨u.val, by omega, h⟩
      · rintro ⟨v, v1, v2⟩
        rcases Nat.lt_or_ge v u.val with hlt' | hge
        · exact Or.inl ⟨v, hlt', v2⟩
        · have : v = u.val := by omega
          subst this; exact Or.inr v2
    · simp [WP.uncurry']
  · have : u.val = size p := by scalar_tac
    simp only [WP.spec_ok, WP.uncurry', Option.some.injEq]
    rintro _ rfl
    exact ⟨hf, fun c => by rw [inv, this]⟩
termination_by size p - u.val
decreasing_by (have : (1#usize).val = 1 := rfl); omega

theorem met_spec {P : Type _} {inst : Poll P} (ans : Answers inst) (ar : Arena g fair nodes t p)
    (goal : Goal) (hg : GoalOk fair t goal) (ha : active.length = size p) (hl : label.length = size p)
    (hll : ∀ u < size p, bit active u → nth label u < size p) (poll : P) :
    met inst fair t p goal active label poll ⦃ o _ => ∀ r, o = some r → Found fair t p active label goal r ⦄ := by
  unfold met
  simp only []
  step as ⟨f, f1, f2⟩
  have hn : active.len.val = size p := by simpa using ha
  refine met_loop_spec ans ar goal hg ha hl hll poll active.len hn f 0#usize (by simp) (by omega) (fun c => ?_)
  constructor
  · intro h; rw [bit, f1, Vec.getElem!_replicate] at h; split at h <;> simp at h
  · rintro ⟨v, hv, _⟩; simp at hv

/-- What `discard` removes. -/
def Gone (fair : alloc.vec.Vec Class) (p : Product) (goal : Goal) (active found : alloc.vec.Vec Bool)
    (label : alloc.vec.Vec Usize) (u : ℕ) : Prop :=
  bit active u ∧ ¬ bit found (nth label u) ∧ Avoids fair p goal u

structure Discarded (fair : alloc.vec.Vec Class) (p : Product) (goal : Goal) (active found : alloc.vec.Vec Bool)
    (label : alloc.vec.Vec Usize) (lo : ℕ) (keep fail keep' fail' : alloc.vec.Vec Bool) : Prop where
  keepLen : keep'.length = size p
  failLen : fail'.length = size p
  keepIff : ∀ v, bit keep' v ↔ bit keep v ∧ ¬ (lo ≤ v ∧ v < size p ∧ Gone fair p goal active found label v)
  failIff : ∀ c, bit fail' c ↔ bit fail c ∨ ∃ v, lo ≤ v ∧ v < size p ∧ Gone fair p goal active found label v ∧ nth label v = c

theorem discard_loop_spec (ar : Arena g fair nodes t p) (goal : Goal) (hg : GoalOk fair t goal)
    (ha : active.length = size p) (hl : label.length = size p)
    (hll : ∀ u < size p, bit active u → nth label u < size p) (found keep fail : alloc.vec.Vec Bool) (u : Usize)
    (hu : u.val ≤ size p) (hf : found.length = size p) (hk : keep.length = size p) (hfa : fail.length = size p) :
    discard_loop fair p goal active label found keep fail u ⦃ k' f' =>
      Discarded fair p goal active found label u.val keep fail k' f' ⦄ := by
  unfold discard_loop
  simp only []
  split
  · have hlt : u.val < size p := by scalar_tac
    step as ⟨b, hb⟩
    have key : (if b then do
          let c ← label.index_usize u
          let b1 ← found.index_usize c
          if b1 then Result.ok (keep, fail)
          else do
            let b2 ← leaves_node fair p goal u
            if b2 then do
              let (_, back) ← keep.index_mut_usize u
              let (_, back1) ← fail.index_mut_usize c
              let fail3 := back1 true
              let keep2 := back false
              Result.ok (keep2, fail3)
            else Result.ok (keep, fail)
        else Result.ok (keep, fail)) ⦃ k f => k.length = size p ∧ f.length = size p ∧
          (∀ v, bit k v ↔ bit keep v ∧ ¬ (v = u.val ∧ Gone fair p goal active found label v)) ∧
          (∀ c, bit f c ↔ bit fail c ∨ (Gone fair p goal active found label u.val ∧ nth label u.val = c)) ⦄ := by
      have nothing : ¬ Gone fair p goal active found label u.val →
          (keep.length = size p ∧ fail.length = size p ∧
          (∀ v, bit keep v ↔ bit keep v ∧ ¬ (v = u.val ∧ Gone fair p goal active found label v)) ∧
          (∀ c, bit fail c ↔ bit fail c ∨ (Gone fair p goal active found label u.val ∧ nth label u.val = c))) := by
        intro hn
        exact ⟨hk, hfa, fun v => ⟨fun h => ⟨h, by rintro ⟨rfl, h'⟩; exact hn h'⟩, fun h => h.1⟩,
          fun c => ⟨Or.inl, fun h => h.resolve_right (fun h => hn h.1)⟩⟩
      split
      · have hact : bit active u.val := by rw [bit, ← hb]; assumption
        have hlu := hll _ hlt hact
        step as ⟨c, hc⟩
        have hc' : c.val = nth label u.val := by rw [hc]
        step as ⟨b1, hb1⟩
        split
        · have hfc : bit found (nth label u.val) := by rw [← hc', bit, ← hb1]; assumption
          simp only [WP.spec_ok, WP.uncurry']
          exact nothing (fun h => h.2.1 hfc)
        · have hfc : ¬ bit found (nth label u.val) := by rw [← hc', bit, ← hb1]; assumption
          step with leaves_node_spec ar goal u hg hlt as ⟨b2, hb2⟩
          split
          · have hgone : Gone fair p goal active found label u.val := ⟨hact, hfc, hb2.mp (by assumption)⟩
            step as ⟨_, k1, e1⟩
            step as ⟨_, k2, e2⟩
            subst e1 e2
            refine ⟨by simpa using hk, by simpa using hfa, fun v => ?_, fun d => ?_⟩
            · rw [bit_set (by omega)]
              split
              · rename_i e; subst e; simp [hgone]
              · rename_i e; exact ⟨fun h => ⟨h, fun h' => e h'.1⟩, fun h => h.1⟩
            · rw [bit_set_true (by omega), hc']
              constructor
              · rintro (h | h)
                · exact Or.inr ⟨hgone, h.symm⟩
                · exact Or.inl h
              · rintro (h | h)
                · exact Or.inr h
                · exact Or.inl h.2.symm
          · simp only [WP.spec_ok, WP.uncurry']
            exact nothing (fun h => absurd (hb2.mpr h.2.2) (by assumption))
      · have hact : ¬ bit active u.val := by rw [bit, ← hb]; assumption
        simp only [WP.spec_ok, WP.uncurry']
        exact nothing (fun h => hact h.1)
    step with key as ⟨k1, f1, h1, h2, h3, h4⟩
    step as ⟨u1, hu1⟩
    refine WP.spec_mono (discard_loop_spec ar goal hg ha hl hll found k1 f1 u1 (by omega) hf h1 h2) ?_
    rintro ⟨k', f'⟩ ⟨z1, z2, z3, z4⟩
    refine ⟨z1, z2, fun v => ?_, fun c => ?_⟩
    · rw [z3, h3]
      constructor
      · rintro ⟨⟨a, b⟩, c⟩
        refine ⟨a, fun ⟨d1, d2, d3⟩ => ?_⟩
        rcases Nat.eq_or_lt_of_le d1 with e | e
        · exact b ⟨e.symm, d3⟩
        · exact c ⟨by omega, d2, d3⟩
      · rintro ⟨a, b⟩
        exact ⟨⟨a, fun ⟨d1, d2⟩ => b ⟨by omega, by omega, d2⟩⟩, fun ⟨d1, d2, d3⟩ => b ⟨by omega, d2, d3⟩⟩
    · rw [z4, h4]
      constructor
      · rintro ((a | ⟨a, b⟩) | ⟨v, d1, d2⟩)
        · exact Or.inl a
        · exact Or.inr ⟨u.val, le_rfl, hlt, a, b⟩
        · exact Or.inr ⟨v, by omega, d2⟩
      · rintro (a | ⟨v, d1, d2, d3⟩)
        · exact Or.inl (Or.inl a)
        · rcases Nat.eq_or_lt_of_le d1 with e | e
          · subst e; exact Or.inl (Or.inr d3)
          · exact Or.inr ⟨v, by omega, d2, d3⟩
  · have : u.val = size p := by scalar_tac
    simp only [WP.spec_ok, WP.uncurry']
    exact ⟨hk, hfa, fun v => ⟨fun h => ⟨h, fun h' => by omega⟩, fun h => h.1⟩,
      fun c => ⟨Or.inl, fun h => h.resolve_right (by rintro ⟨v, h1, h2, _⟩; omega)⟩⟩
termination_by size p - u.val
decreasing_by (have : (1#usize).val = 1 := rfl); omega

/-- A set of nodes that no goal rules out. -/
def Safe (fair : alloc.vec.Vec Class) (t : Tableau) (p : Product) (active : alloc.vec.Vec Bool)
    (label : alloc.vec.Vec Usize) (core : ℕ → Prop) : Prop :=
  ∀ goal found, GoalOk fair t goal → Relevant t goal → Found fair t p active label goal found →
    ∀ v, core v → ¬ Gone fair p goal active found label v

theorem judge_loop_spec {P : Type _} {inst : Poll P} (ans : Answers inst) (ar : Arena g fair nodes t p)
    (ha : active.length = size p) (hl : label.length = size p)
    (hll : ∀ u < size p, bit active u → nth label u < size p) (keep fail : alloc.vec.Vec Bool) (poll : P)
    (goals i : Usize) (hgs : goals.val = 1 + fair.length + t.eventual.length)
    (hk : keep.length = size p) (hf : fail.length = size p) (core : ℕ → Prop)
    (safe : Safe fair t p active label core) (hcore : ∀ v, core v → bit keep v) :
    judge_loop inst fair t.eventual t.letters t.letter t.sets t.cases t.first t.leaves p active label keep fail
      poll goals i ⦃ r k f _ => k.length = size p ∧ f.length = size p ∧ (r = true → ∀ v, core v → bit k v) ⦄ := by
  unfold judge_loop
  split
  · have hlt : i.val < goals.val := by scalar_tac
    step with goal_spec (fair := fair) (t := t) i (by omega) as ⟨gl, hgl⟩
    step with relevant_spec (fair := fair) (t := t) gl hgl as ⟨b, hb⟩
    split
    · step with met_spec ans ar gl hgl ha hl hll poll as ⟨o, poll1, ho⟩
      cases o with
      | none => simp only [WP.spec_ok, WP.uncurry']; exact ⟨hk, hf, fun h => absurd h (by simp)⟩
      | some found =>
        have hfo := ho found rfl
        simp only []
        step with discard_loop_spec ar gl hgl ha hl hll found keep fail 0#usize (by simp) hfo.length hk hf
          as ⟨k1, f1, hd⟩
        step as ⟨i1, hi1⟩
        refine judge_loop_spec ans ar ha hl hll k1 f1 poll1 goals i1 hgs hd.keepLen hd.failLen core safe (fun v hv => ?_)
        rw [hd.keepIff]
        exact ⟨hcore v hv, fun h => safe gl found hgl (hb.mp (by assumption)) hfo v hv h.2.2⟩
    · step as ⟨i1, hi1⟩
      exact judge_loop_spec ans ar ha hl hll keep fail poll goals i1 hgs hk hf core safe hcore
  · simp only [WP.spec_ok, WP.uncurry']
    exact ⟨hk, hf, fun _ => hcore⟩
termination_by goals.val - i.val
decreasing_by all_goals (have : (1#usize).val = 1 := rfl); omega

theorem judge_spec {P : Type _} {inst : Poll P} (ans : Answers inst) (ar : Arena g fair nodes t p)
    (ha : active.length = size p) (hl : label.length = size p)
    (hll : ∀ u < size p, bit active u → nth label u < size p) (keep fail : alloc.vec.Vec Bool) (poll : P)
    (hk : keep.length = size p) (hf : fail.length = size p) (core : ℕ → Prop)
    (safe : Safe fair t p active label core) (hcore : ∀ v, core v → bit keep v) :
    judge inst fair t p active label keep fail poll ⦃ r k f _ => k.length = size p ∧ f.length = size p ∧
      (r = true → ∀ v, core v → bit k v) ⦄ := by
  have h1 := ar.classes.1
  have h2 := ar.eventual
  have h3 := ar.small
  unfold judge
  simp only []
  step as ⟨i1, hi1⟩
  step as ⟨goals, hgs⟩
  exact judge_loop_spec ans ar ha hl hll keep fail poll goals 0#usize (by rw [hgs, hi1]; simp) hk hf core safe hcore

@[step]
theorem passed_loop_spec (ha : active.length = size p) (hl : label.length = size p)
    (hll : ∀ u < size p, bit active u → nth label u < size p) (fail : alloc.vec.Vec Bool)
    (hf : fail.length = size p) (u : Usize) (hu : u.val ≤ size p) :
    passed_loop active label fail u ⦃ r => r.val ≤ size p ∧
      (r.val < size p → bit active r.val ∧ ¬ bit fail (nth label r.val)) ⦄ := by
  unfold passed_loop
  simp only []
  split
  · have hlt : u.val < size p := by scalar_tac
    step as ⟨b, hb⟩
    split
    · have hact : bit active u.val := by rw [bit, ← hb]; assumption
      have hlu := hll _ hlt hact
      step as ⟨c, hc⟩
      step as ⟨b1, hb1⟩
      split
      · step as ⟨u1, hu1⟩
        exact passed_loop_spec ha hl hll fail hf u1 (by omega)
      · simp only [WP.spec_ok]
        refine ⟨hu, fun _ => ⟨hact, ?_⟩⟩
        rw [bit, nth, ← hc, ← hb1]; assumption
    · step as ⟨u1, hu1⟩
      exact passed_loop_spec ha hl hll fail hf u1 (by omega)
  · have : u.val = size p := by scalar_tac
    simp only [WP.spec_ok]
    exact ⟨by omega, fun h => by omega⟩
termination_by size p - u.val
decreasing_by all_goals (have : (1#usize).val = 1 := rfl); omega

@[step]
theorem any_loop_spec (v : alloc.vec.Vec Bool) (i : Usize) :
    any_loop v i ⦃ b => (b = true ↔ ∃ j, i.val ≤ j ∧ j < v.length ∧ bit v j) ⦄ := by
  unfold any_loop
  simp only []
  split
  · have hlt : i.val < v.length := by scalar_tac
    step as ⟨b, hb⟩
    split
    · simp only [WP.spec_ok, true_iff]; exact ⟨i.val, le_rfl, hlt, by rw [bit, ← hb]; assumption⟩
    · step as ⟨j, hj⟩
      step as ⟨r, hr⟩
      rw [hr]
      constructor
      · rintro ⟨x, a, b'⟩; exact ⟨x, by omega, b'⟩
      · rintro ⟨x, a, c, d⟩
        have : x ≠ i.val := by
          rintro rfl; rw [bit, ← hb] at d; exact absurd d (by assumption)
        exact ⟨x, by omega, c, d⟩
  · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
    rintro ⟨x, a, c, _⟩; scalar_tac
termination_by v.length - i.val
decreasing_by scalar_decr_tac

/-! ### The core of a path survives -/

/-- Visited infinitely often. -/
def Core (u : ℕ → ℕ) (v : ℕ) : Prop := InfOften (fun i => u i = v)

theorem core_eventually {u : ℕ → ℕ} {n : ℕ} (h : ∀ i, u i < n) : ∃ T, ∀ i, T ≤ i → Core u (u i) := by
  have key : ∀ m, ∃ T, ∀ v < m, ¬ Core u v → ∀ i, T ≤ i → u i ≠ v := by
    intro m
    induction m with
    | zero => exact ⟨0, fun v hv => by omega⟩
    | succ m ih =>
      obtain ⟨T, hT⟩ := ih
      by_cases hc : Core u m
      · refine ⟨T, fun v hv hn => ?_⟩
        rcases Nat.lt_or_ge v m with hlt | hge
        · exact hT v hlt hn
        · exact absurd (show Core u v by rwa [show v = m by omega]) hn
      · simp only [Core, InfOften] at hc
        push Not at hc
        obtain ⟨S, hS⟩ := hc
        refine ⟨max T S, fun v hv hn i hi => ?_⟩
        rcases Nat.lt_or_ge v m with hlt | hge
        · exact hT v hlt hn i (by omega)
        · rw [show v = m by omega]; exact hS i (by omega)
  obtain ⟨T, hT⟩ := key n
  refine ⟨T, fun i hi => ?_⟩
  by_contra hn
  exact hT _ (h i) hn i hi rfl

/-- What a path must do for the search to be unable to discard it. -/
structure Persistent (fair : alloc.vec.Vec Class) (t : Tableau) (p : Product) (u x : ℕ → ℕ) : Prop where
  lt : ∀ i, u i < size p
  edge : ∀ i, nth p.row (u i) ≤ x i ∧ x i < nth p.row (u i + 1)
  next : ∀ i, u (i + 1) = nth p.dst (x i)
  goals : ∀ goal, GoalOk fair t goal → Relevant t goal → ∀ T, (∀ i, T ≤ i → ¬ Meets fair t p goal (u i) (x i)) →
    ∀ v, Core u v → ¬ Avoids fair p goal v

theorem Persistent.safe {u x : ℕ → ℕ} (h : Persistent fair t p u x) {rows : RowsOk p.row p.dst (size p)}
    (labels : Labels rows active label) (hact : ∀ v, Core u v → bit active v) :
    Safe fair t p active label (Core u) := by
  rintro goal found hg hr hf v hv ⟨_, h2, h3⟩
  obtain ⟨T, hT⟩ := core_eventually h.lt
  have reach : ∀ d i, T ≤ i → (gr rows active).Reach (u i) (u (i + d)) := by
    intro d
    induction d with
    | zero => intro i _; exact Scc.Gr.Reach.refl _
    | succ d ih =>
      intro i hi
      refine (ih i hi).trans (Scc.Gr.Edge.reach ?_)
      exact ⟨h.lt _, hact _ (hT _ (by omega)), hact _ (hT (i + d + 1) (by omega)), x (i + d), (h.edge _).1, (h.edge _).2,
        (h.next _).symm⟩
  have between : ∀ a b, Core u a → Core u b → (gr rows active).Reach a b := by
    intro a b ha hb
    obtain ⟨i, i1, i2⟩ := ha T
    obtain ⟨j, j1, j2⟩ := hb i
    have := reach (j - i) i i1
    rwa [show i + (j - i) = j by omega, i2, j2] at this
  have ltc : ∀ a, Core u a → a < size p := by
    intro a ha; obtain ⟨i, _, e⟩ := ha 0; rw [← e]; exact h.lt i
  have same : ∀ a, Core u a → nth label a = nth label v := fun a ha =>
    (labels.iff a (ltc a ha) v (ltc v hv) (hact a ha) (hact v hv)).mpr ⟨between a v ha hv, between v a hv ha⟩
  refine h.goals goal hg hr T (fun i hi hm => h2 ?_) v hv h3
  rw [hf.iff]
  refine ⟨u i, h.lt i, hact _ (hT i hi), same _ (hT i hi), x i, ⟨(h.edge i).1, (h.edge i).2, ?_, ?_⟩, hm⟩
  · rw [← h.next]; exact hact _ (hT _ (by omega))
  · rw [← h.next, same _ (hT _ (by omega)), same _ (hT i hi)]

/-- What the search returns with a component. -/
def FoundOk (p : Product) : Candidate → Prop
  | .Found v active label => v.val < size p ∧ active.length = size p ∧ label.length = size p ∧
      ∀ u < size p, bit active u → nth label u < size p
  | _ => True

theorem accepting_loop_spec {P : Type _} {inst : Poll P} (ans : Answers inst) (ar : Arena g fair nodes t p)
    (core : ℕ → Prop) (hlt : ∀ v, core v → v < size p)
    (safe : ∀ active label, Labels ar.rows active label → (∀ v, core v → bit active v) →
      Safe fair t p active label core)
    (poll : P) (n : Usize) (hn : n.val = size p)
    (active : alloc.vec.Vec Bool) (round : Usize) (ha : active.length = size p) (hact : ∀ v, core v → bit active v) :
    accepting_loop inst fair t p.pairs.left p.pairs.right p.pairs.head p.pairs.link p.via p.parent p.row p.dst
      p.edge p.leaf poll n active round ⦃ c _ => (c = Candidate.Empty → ∀ v, ¬ core v) ∧ FoundOk p c ⦄ := by
  have hsz := ar.ok.small
  unfold accepting_loop
  split
  · have hle : round.val ≤ n.val := by scalar_tac
    step as ⟨b, hb⟩
    split
    · step with components_spec ans ar.rows poll ha as ⟨o, poll1, ho⟩
      cases o with
      | none => simp [FoundOk]
      | some label =>
        have labels := ho label rfl
        have hll : ∀ u < size p, bit active u → nth label u < size p := fun u hu hx => (labels.member u hu hx).1
        simp only []
        step as ⟨keep, hkeep⟩
        step as ⟨fail, f1, f2⟩
        step with judge_spec ans ar ha labels.length hll keep fail poll1 (by rw [hkeep]; exact ha) (by omega) core
          (safe active label labels hact) (by rw [hkeep]; exact hact) as ⟨r, k1, f1', poll2, h1, h2, h3⟩
        split
        · step with passed_loop_spec ha labels.length hll f1' h2 0#usize (by simp) as ⟨w, w1, w2⟩
          split
          · have hw : w.val < size p := by scalar_tac
            simp only [WP.spec_ok, WP.uncurry', reduceCtorEq, false_implies, true_and, FoundOk]
            exact ⟨hw, ha, labels.length, hll⟩
          · step as ⟨round1, hr1⟩
            exact accepting_loop_spec ans ar core hlt safe poll2 n hn k1 round1 h1 (h3 (by assumption))
        · simp [FoundOk]
    · simp only [WP.spec_ok, WP.uncurry', forall_const, FoundOk, and_true]
      intro v hv
      exact absurd (hb.mpr ⟨v, by simp, by rw [ha]; exact hlt v hv, hact v hv⟩) (by assumption)
  · simp [FoundOk]
termination_by n.val + 1 - round.val
decreasing_by (have : (1#usize).val = 1 := rfl); omega

/-- Emptiness means that no path meets every goal. -/
theorem accepting_spec {P : Type _} {inst : Poll P} (ans : Answers inst) (ar : Arena g fair nodes t p)
    (poll : P) :
    accepting inst fair t p poll ⦃ c _ => (c = Candidate.Empty → ∀ u x, ¬ Persistent fair t p u x) ∧
      FoundOk p c ⦄ := by
  unfold accepting
  simp only []
  step as ⟨active, a1, a2⟩
  have hn : p.pairs.left.len.val = size p := by simp [size]
  have hlt : ∀ v, (∃ u x, Persistent fair t p u x ∧ Core u v) → v < size p := by
    rintro v ⟨u, x, h, hv⟩
    obtain ⟨i, _, e⟩ := hv 0
    rw [← e]; exact h.lt i
  refine WP.spec_mono (accepting_loop_spec ans ar (fun v => ∃ u x, Persistent fair t p u x ∧ Core u v) hlt ?_
    poll p.pairs.left.len hn active 0#usize (by omega) (fun v hv => ?_)) ?_
  · rintro active label labels hact goal found hg hr hf v ⟨u, x, h, hv⟩
    exact h.safe labels (fun w hw => hact w ⟨u, x, h, hw⟩) goal found hg hr hf v hv
  · rw [bit, a1, Vec.getElem!_replicate, ite_eq_left (by rw [hn]; exact hlt v hv)]
  · rintro ⟨c, p'⟩ ⟨h1, h2⟩
    refine ⟨fun he u x h => ?_, h2⟩
    obtain ⟨T, hT⟩ := core_eventually h.lt
    exact h1 he _ ⟨u, x, h, hT T le_rfl⟩

end

/-- The path of a fair violating run meets every goal it has to. -/
theorem Follows.persistent {g : Graph} {f : Formula} {fair : alloc.vec.Vec Class} {t : Tableau} {p : Product}
    {q : ℕ} {V : ℕ → ℕ → Prop} {ρ : ℕ → Step} {u x : ℕ → ℕ} (h : Follows g f t p V ρ u x)
    (cl : Closed g f t p q) (sem : Sem f.nodes.val (atomsAlong g f ρ) V) (hfair : FairRun g fair ρ) :
    Persistent fair t p u x := by
  refine ⟨h.lt, h.edge, h.next, fun goal hg hr T hT v hv => ?_⟩
  cases goal with
  | Step => exact absurd trivial (hT T le_rfl)
  | Node w => exact hg.elim
  | Class j =>
    have hf := hfair j.val hg
    simp only [Meets, not_or, not_and] at hT
    have ht : ¬ InfOften (fun i => bit (fair.val[j.val]!).taken (edgeOf g (ρ i))) := by
      intro hi
      obtain ⟨i, i1, i2⟩ := hi T
      exact (hT i i1).1 (by rw [h.graph_edge]; exact i2)
    unfold Fair classOf at hf
    simp only [Avoids]
    cases hs : (fair.val[j.val]!).strong
    · rw [hs] at hf
      exact absurd (hf ⟨T, fun i hi => by
        have := (hT i hi).2 hs
        rw [h.state] at this; exact not_not.mp this⟩) ht
    · rw [hs] at hf
      simp only [true_implies]
      intro he
      refine ht (hf (fun i => ?_))
      obtain ⟨k, k1, k2⟩ := hv i
      exact ⟨k, k1, by
        show bit (fair.val[j.val]!).enabled (ρ k).1
        rw [← h.state, k2]; exact he⟩
  | Until n =>
    have hn : n.val < f.nodes.length := by
      have := cl.setting.eventual.length; simp only [GoalOk] at hg; omega
    obtain ⟨i, i1, i2⟩ := unmet_ends sem hn T
    have := hT i i1
    simp only [Meets, not_not] at this
    exact absurd (h.defer i n.val hn this) i2

end kernel.kernel
