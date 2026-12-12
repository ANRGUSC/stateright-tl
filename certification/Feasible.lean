namespace Certificate.Temporal
open Streett

-- Each position stores its source and slot. All transitions and pair bits
-- are read from the original board. At the end we wrap to entry.
structure Walk where
  hops : List (Nat × Nat)
  entry : Nat
  rank : Nat → Nat → Nat

def Walk.next (t : Walk) (i : Nat) :=
  if i+1 < t.hops.length then i+1 else t.entry

def Walk.pos (t : Walk) : Nat → Nat
  | 0 => 0
  | i+1 => t.next (t.pos i)

def Walk.hop (t : Walk) (i : Nat) := t.hops[i]?.getD (0,0)
def Walk.src (t : Walk) (i : Nat) := (t.hop i).1
def Walk.letter (t : Walk) (b : Board) (i : Nat) :=
  (b.out (t.src i))[(t.hop i).2]?.getD ⟨0,[],⟨[],[]⟩⟩

def legit (b : Board) (t : Walk) : Bool :=
  decide (t.entry < t.hops.length) && b.roots.contains (t.src 0) &&
  (List.range t.hops.length).all fun i =>
    let e := t.letter b i
    decide ((t.hop i).2 < (b.out (t.src i)).length) && e.to == t.src (t.next i) &&
    (List.range b.count).all fun c =>
      e.label.resp.contains c ||
      (decide (t.rank c (t.next i) ≤ t.rank c i) &&
       (!e.label.req.contains c || decide (t.rank c (t.next i) < t.rank c i)))

theorem feasible {b : Board} {t : Walk} (check : legit b t) :
    Run b (fun i => t.src (t.pos i)) (fun i => t.letter b (t.pos i)) ∧
    Fair b.count (fun i => (t.letter b (t.pos i)).label) := by
  simp [legit,List.all_eq_true] at check
  have bound : ∀ i, t.pos i < t.hops.length := by
    intro i
    cases i with
    | zero => exact Nat.lt_of_le_of_lt (Nat.zero_le _) check.1.1
    | succ i =>
      simp only [Walk.pos,Walk.next]
      split
      · assumption
      · exact check.1.1
  constructor
  · refine ⟨check.1.2,?_⟩
    intro i
    have ok := (check.2 _ (bound i)).1
    exact ⟨by simp only [Walk.letter,List.getElem?_eq_getElem ok.1,Option.getD_some]; exact List.getElem_mem ok.1,ok.2⟩
  · intro c hc often k
    apply Classical.byContradiction
    intro h
    let r := fun j => t.rank c (t.pos (k+j))
    have rule (j : Nat) := ((check.2 _ (bound (k+j))).2 _ hc).resolve_left
      (fun hit => h ⟨k+j,by omega,hit⟩)
    have mono : ∀ j, r (j+1) ≤ r j := fun j => (rule j).1
    obtain ⟨m,flat⟩ := stabilizes r mono
    obtain ⟨j,hj,req⟩ := often (k+m)
    let z := j-k
    have equal : k+z=j := by unfold z; omega
    have strict : r (z+1) < r z := (rule z).2.resolve_left (by rw [equal]; exact fun f => f req)
    rw [flat (z+1) (by unfold z; omega),flat z (by unfold z; omega)] at strict
    exact Nat.lt_irrefl _ strict

end Certificate.Temporal
