import Proofs.Cases
/-! The letter of an edge gives the right value to every temporal-free subformula. -/
open Aeneas Aeneas.Std Result Spec

attribute [-simp] List.getElem!_eq_getElem?_getD

namespace kernel.kernel

/-- What a mark for "temporal-free" promises about a node. -/
def PlainNode (plain : alloc.vec.Vec Bool) : Node → Prop
  | .Const _ | .Atom _ => True
  | .Not a => bit plain a.val
  | .And a b | .Or a b => bit plain a.val ∧ bit plain b.val
  | .Next _ | .Until _ _ | .Release _ _ => False

def Settled : Node → Prop
  | .Const _ | .Atom _ => True
  | _ => False

/-- Until and release are the operators that can be put off. -/
def IsEventual : Node → Prop
  | .Until _ _ | .Release _ _ => True
  | _ => False

section
variable {atoms : ℕ}

@[step]
theorem plain_node_spec (node : Node) (plain : alloc.vec.Vec Bool) (h : NodeOk atoms plain.length node) :
    plain_node node plain ⦃ b => (b = true ↔ PlainNode plain node) ⦄ := by
  unfold plain_node
  cases node <;> simp only [NodeOk, PlainNode] at h ⊢
  case Const => simp
  case Atom => simp
  case Not a => step as ⟨b, hb⟩; rw [hb]
  case Next => simp
  case Until => simp
  case Release => simp
  all_goals
    step as ⟨x, hx⟩
    split
    · step as ⟨y, hy⟩
      rw [hy]; exact ⟨fun h' => ⟨by rw [bit, ← hx]; assumption, h'⟩, fun h' => h'.2⟩
    · simp only [WP.spec_ok, Bool.false_eq_true, false_iff]
      rintro ⟨h1, _⟩; rw [bit, ← hx] at h1; exact absurd h1 (by assumption)

structure PlainOk (nodes : alloc.vec.Vec Node) (plain : alloc.vec.Vec Bool) : Prop where
  length : plain.length = nodes.length
  iff : ∀ i < nodes.length, (bit plain i ↔ PlainNode plain nodes.val[i]!)

theorem PlainNode.congr {p q : alloc.vec.Vec Bool} {node : Node} {i : ℕ} (h : NodeOk atoms i node)
    (e : ∀ j < i, (bit p j ↔ bit q j)) : PlainNode p node ↔ PlainNode q node := by
  cases node <;> simp only [NodeOk, PlainNode] at h ⊢
  · exact e _ h
  · rw [e _ h.1, e _ h.2]
  · rw [e _ h.1, e _ h.2]

theorem bit_push {v w : alloc.vec.Vec Bool} {x : Bool} (h : w.val = v.val ++ [x]) (i : ℕ) :
    bit w i ↔ if i < v.length then bit v i else i = v.length ∧ x = true := by
  simp only [bit, get_push h]
  split
  · rfl
  · split
    · simp [*]
    · simp [*]

@[step]
theorem plain_nodes_loop_spec (nodes : alloc.vec.Vec Node) (plain : alloc.vec.Vec Bool) (i : Usize)
    (hN : NodesOk nodes atoms) (hl : plain.length = i.val) (hi : i.val ≤ nodes.length)
    (hp : ∀ j < i.val, (bit plain j ↔ PlainNode plain nodes.val[j]!)) :
    plain_nodes_loop nodes plain i ⦃ r => PlainOk nodes r ⦄ := by
  unfold plain_nodes_loop
  simp only []
  split
  · have him : i.val < nodes.length := by scalar_tac
    have hok := hN i.val him
    step as ⟨n, hn⟩
    rw [← hn] at hok
    step with plain_node_spec (atoms := atoms) n plain (by rw [hl]; exact hok) as ⟨v, hv⟩
    step as ⟨p1, e1, e2⟩
    step as ⟨j, hj⟩
    refine plain_nodes_loop_spec nodes p1 j hN (by omega) (by omega) (fun k hk => ?_)
    have agree : ∀ x < i.val, (bit p1 x ↔ bit plain x) := by
      intro x hx; rw [bit_push e1, ite_eq_left (by omega)]
    rcases Nat.lt_or_ge k i.val with hlt | hge
    · rw [agree k hlt, hp k hlt]
      exact PlainNode.congr (hN k (by omega)) (fun x hx => (agree x (by omega)).symm)
    · have : k = i.val := by omega
      subst this
      rw [bit_push e1, ite_eq_right (by omega), ← hn, PlainNode.congr hok agree, ← hv]
      exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  · simp only [WP.spec_ok]
    have : i.val = nodes.length := by scalar_tac
    exact ⟨by omega, fun k hk => hp k (by omega)⟩
termination_by nodes.length - i.val
decreasing_by scalar_decr_tac

@[step]
theorem eventual_node_spec (node : Node) : eventual_node node ⦃ b => (b = true ↔ IsEventual node) ⦄ := by
  unfold eventual_node
  cases node <;> simp [IsEventual]

/-- The marks of the operators that can be put off. -/
structure EventualOk (nodes : alloc.vec.Vec Node) (ev : alloc.vec.Vec Bool) : Prop where
  length : ev.length = nodes.length
  iff : ∀ i < nodes.length, (bit ev i ↔ IsEventual nodes.val[i]!)

@[step]
theorem eventual_nodes_loop_spec (nodes : alloc.vec.Vec Node) (out : alloc.vec.Vec Bool) (i : Usize)
    (hl : out.length = i.val) (hi : i.val ≤ nodes.length)
    (hp : ∀ j < i.val, (bit out j ↔ IsEventual nodes.val[j]!)) :
    eventual_nodes_loop nodes out i ⦃ r => EventualOk nodes r ⦄ := by
  unfold eventual_nodes_loop
  simp only []
  split
  · have him : i.val < nodes.length := by scalar_tac
    step as ⟨n, hn⟩
    step as ⟨v, hv⟩
    step as ⟨p1, e1, e2⟩
    step as ⟨j, hj⟩
    refine eventual_nodes_loop_spec nodes p1 j (by omega) (by omega) (fun k hk => ?_)
    rw [bit_push e1]
    split
    · exact hp k (by omega)
    · have : k = i.val := by omega
      subst this
      rw [← hn, ← hv]; exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
  · simp only [WP.spec_ok]
    have : i.val = nodes.length := by scalar_tac
    exact ⟨by omega, fun k hk => hp k (by omega)⟩
termination_by nodes.length - i.val
decreasing_by scalar_decr_tac

/-- The equations for constants, atoms and Boolean connectives on edge `e`. -/
def EdgeAt (f : Formula) (e : ℕ) (now : ℕ → Prop) (i : ℕ) : Node → Prop
  | .Const b => (now i ↔ b = true)
  | .Atom a => (now i ↔ bit f.atoms.val[a.val]! e)
  | .Not a => (now i ↔ ¬ now a.val)
  | .And a b => (now i ↔ now a.val ∧ now b.val)
  | .Or a b => (now i ↔ now a.val ∨ now b.val)
  | _ => True

def OnEdge (f : Formula) (e : ℕ) (now : ℕ → Prop) : Prop :=
  ∀ i < f.nodes.length, EdgeAt f e now i f.nodes.val[i]!

/-- The first `n` codes of the letter of edge `e`. -/
structure Reads (f : Formula) (plain : alloc.vec.Vec Bool) (e : ℕ) (val : alloc.vec.Vec U8) : Prop where
  other : ∀ i < val.length, ¬ bit plain i → dig val i = 0
  code : ∀ i < val.length, bit plain i → dig val i = 1 ∨ dig val i = 2
  right : ∀ now, OnEdge f e now → ∀ i < val.length, bit plain i → (dig val i = 1 ↔ now i)

@[step]
theorem read_node_spec (f : Formula) (plain : alloc.vec.Vec Bool) (i e : Usize) (val : alloc.vec.Vec U8)
    (ok : FormulaOk f edges) (he : e.val < edges) (hP : PlainOk f.nodes plain) (hi : i.val < f.nodes.length)
    (hv : val.length = i.val) (hr : Reads f plain e.val val) (hp : bit plain i.val) :
    read_node f i e val ⦃ b => ∀ now, OnEdge f e.val now → (b = true ↔ now i.val) ⦄ := by
  have hn := ok.nodes i.val hi
  have hpn := (hP.iff i.val hi).mp hp
  have eq : ∀ now, OnEdge f e.val now → EdgeAt f e.val now i.val f.nodes.val[i.val]! := fun now h => h i.val hi
  have rd : ∀ (a : Usize) (x : U8), a.val < i.val → bit plain a.val → x = val.val[a.val]! →
      ∀ now, OnEdge f e.val now → (x = 1#u8 ↔ now a.val) := by
    intro a x h1 h2 hx now h
    rw [← hr.right now h a.val (by omega) h2, Vec.uv_eq, hx]; exact Iff.rfl
  unfold read_node
  step as ⟨n, hn'⟩
  rw [← hn'] at hn hpn eq
  cases n <;> simp only [NodeOk, PlainNode, EdgeAt] at hn hpn eq ⊢
  case Const v => simp only [WP.spec_ok]; intro now h; rw [eq now h]
  case Atom a =>
    step as ⟨t, ht⟩
    have := ok.atoms a.val hn
    rw [← ht] at this
    step as ⟨b, hb⟩
    rename_i now h
    rw [eq now h, hb, ht]
  case Not a =>
    step as ⟨x, hx⟩
    intro now h
    rw [eq now h, ← rd a x hn hpn hx now h]; simp
  case And a b =>
    step as ⟨x, hx⟩
    split
    · step as ⟨y, hy⟩
      intro now h
      have h1 := rd a x hn.1 hpn.1 hx now h
      have h2 := rd b y hn.2 hpn.2 hy now h
      rw [eq now h, decide_eq_true_eq]; tauto
    · simp only [WP.spec_ok]
      intro now h
      have h1 := rd a x hn.1 hpn.1 hx now h
      rw [eq now h]; simp only [Bool.false_eq_true]; tauto
  case Or a b =>
    step as ⟨x, hx⟩
    split
    · simp only [WP.spec_ok]
      intro now h
      have h1 := rd a x hn.1 hpn.1 hx now h
      rw [eq now h]; simp only [true_iff]; tauto
    · step as ⟨y, hy⟩
      intro now h
      have h1 := rd a x hn.1 hpn.1 hx now h
      have h2 := rd b y hn.2 hpn.2 hy now h
      rw [eq now h, decide_eq_true_eq]; tauto

theorem dig_push {v w : alloc.vec.Vec U8} {x : U8} (h : w.val = v.val ++ [x]) (i : ℕ) :
    dig w i = if i < v.length then dig v i else if i = v.length then x.val else 0 := by
  simp only [dig, get_push h]
  split_ifs <;> rfl

/-- A letter that is right for edge `e`. -/
structure LetterFor (f : Formula) (e : ℕ) (L : alloc.vec.Vec U8) : Prop where
  ok : LetterOk f.nodes L
  right : ∀ now, OnEdge f e now → Compat L now

@[step]
theorem read_letter_loop_spec (f : Formula) (plain : alloc.vec.Vec Bool) (e : Usize)
    (val : alloc.vec.Vec U8) (i : Usize) (ok : FormulaOk f edges) (he : e.val < edges)
    (hP : PlainOk f.nodes plain) (hv : val.length = i.val) (hi : i.val ≤ f.nodes.length)
    (hr : Reads f plain e.val val) :
    read_letter_loop f plain e val i ⦃ L => LetterFor f e.val L ⦄ := by
  unfold read_letter_loop
  simp only []
  split
  · have him : i.val < f.nodes.length := by scalar_tac
    have hpl := hP.length
    step as ⟨b, hb⟩
    have key : (if b then do
          let b1 ← read_node f i e val
          code b1
        else Result.ok 0#u8) ⦃ v => (¬ bit plain i.val → v.val = 0) ∧ (bit plain i.val → v.val = 1 ∨ v.val = 2) ∧
          ∀ now, OnEdge f e.val now → bit plain i.val → (v.val = 1 ↔ now i.val) ⦄ := by
      split
      · have hp : bit plain i.val := by rw [bit, ← hb]; assumption
        step with read_node_spec f plain i e val ok he hP him hv hr hp as ⟨b1, hb1⟩
        step as ⟨c, hc⟩
        refine ⟨fun h => absurd hp h, by rw [hc]; split <;> omega, fun now h => ?_⟩
        rw [← hb1 now h, hc]; split <;> simp [*]
      · have hp : ¬ bit plain i.val := by rw [bit, ← hb]; assumption
        simp only [WP.spec_ok]
        exact ⟨fun _ => rfl, fun h => absurd h hp, fun _ _ h => absurd h hp⟩
    step with key as ⟨v, v1, v2, v3⟩
    step as ⟨val1, e1, e2⟩
    step as ⟨j, hj⟩
    refine read_letter_loop_spec f plain e val1 j ok he hP (by omega) (by omega) ⟨?_, ?_, ?_⟩
    · intro k hk hp
      rw [dig_push e1]; split
      · exact hr.other k (by assumption) hp
      · rw [ite_eq_left (by omega)]; exact v1 (by rwa [show i.val = k by omega])
    · intro k hk hp
      rw [dig_push e1]; split
      · exact hr.code k (by assumption) hp
      · rw [ite_eq_left (by omega)]; exact v2 (by rwa [show i.val = k by omega])
    · intro now h k hk hp
      rw [dig_push e1]; split
      · exact hr.right now h k (by assumption) hp
      · rw [ite_eq_left (by omega)]
        have := v3 now h (by rwa [show i.val = k by omega])
        rwa [show i.val = k by omega] at this
  · simp only [WP.spec_ok]
    have hvl : val.length = f.nodes.length := by scalar_tac
    refine ⟨⟨hvl, fun k hk => ?_, fun k hk => ?_⟩, fun now h k hk => ?_⟩
    · by_cases hp : bit plain k
      · have := hr.code k hk hp; omega
      · have := hr.other k hk hp; omega
    · have := hP.iff k hk
      split <;> rename_i e <;> try trivial
      all_goals
        rw [e] at this
        have := hr.code k (by omega) (this.mpr trivial); omega
    · by_cases hp : bit plain k
      · have h1 := hr.right now h k hk hp
        exact ⟨h1.mp, fun h2 h3 => by have := h1.mpr h3; omega⟩
      · have := hr.other k hk hp
        exact ⟨fun h => by omega, fun h => by omega⟩
termination_by f.nodes.length - i.val
decreasing_by scalar_decr_tac

/-- Every edge has the number of a letter that is right for it. -/
structure LettersOk (f : Formula) (n : ℕ) (pool : Pool) (letter : alloc.vec.Vec Usize) : Prop where
  all : ∀ a < pool.items.length, LetterOk f.nodes pool.items.val[a]!
  edge : ∀ e < n, nth letter e < pool.items.length ∧ LetterFor f e pool.items.val[nth letter e]!

theorem read_letters_loop_spec {P : Type _} {inst : Poll P} (ans : Answers inst) (f : Formula)
    (plain : alloc.vec.Vec Bool) (edges : Usize) (pool : Pool) (poll : P) (out : alloc.vec.Vec Usize)
    (e : Usize) (ok : FormulaOk f edges.val) (hP : PlainOk f.nodes plain) (hpool : PoolOk pool)
    (hl : out.length = e.val) (he : e.val ≤ edges.val) (hE : edges.val ≤ 4000000000)
    (hr : LettersOk f e.val pool out) :
    read_letters_loop inst f plain edges pool poll out e ⦃ o pool' _ => ∀ r, o = some r →
      r.length = edges.val ∧ LettersOk f edges.val pool' r ⦄ := by
  unfold read_letters_loop
  split
  · have hlt : e.val < edges.val := by scalar_tac
    step with poll_spec' ans poll as ⟨b, poll1⟩
    split
    · step with read_letter_loop_spec f plain e (alloc.vec.Vec.new U8) 0#usize ok hlt hP rfl (by simp)
        ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun i hi => absurd hi (Nat.not_lt_zero _),
          fun _ _ i hi => absurd hi (Nat.not_lt_zero _)⟩ as ⟨L, hL⟩
      step with number_spec pool L hpool as ⟨o, p1, n1⟩
      cases o with
      | none => simp [WP.uncurry']
      | some a =>
        obtain ⟨a1, a2⟩ := n1.2.2 a rfl
        simp only []
        step as ⟨out1, o1, o2⟩
        step as ⟨e1, he1⟩
        refine read_letters_loop_spec ans f plain edges p1 poll1 out1 e1 ok hP n1.1 (by omega) (by omega) hE
          ⟨n1.all (Q := fun v => LetterOk f.nodes v) hr.all hL.ok, fun x hx => ?_⟩
        rw [nth_push o1]
        split
        · obtain ⟨h1, h2⟩ := hr.edge x (by omega)
          exact ⟨lt_of_lt_of_le h1 n1.ext.le, by rw [n1.ext.get h1]; exact h2⟩
        · rw [ite_eq_left (by omega), a2]
          exact ⟨a1, by rwa [show x = e.val by omega]⟩
    · simp [WP.uncurry']
  · have : e.val = edges.val := by scalar_tac
    simp only [WP.spec_ok, WP.uncurry', Option.some.injEq]
    rintro _ rfl
    exact ⟨by omega, by rw [← this]; exact hr⟩
termination_by edges.val - e.val
decreasing_by scalar_decr_tac

end
end kernel.kernel
