-- One rank per pruning round. No assumptions about how SCCs were computed.
namespace Certificate.Streett

abbrev V := Nat × List Bool

structure Mark where
  req : List Nat
  resp : List Nat

def Inf (p : Nat → Prop) := ∀ i, ∃ j, i ≤ j ∧ p j

def Fair (count : Nat) (w : Nat → Mark) :=
  ∀ c, c < count → Inf (fun i => c ∈ (w i).req) → Inf (fun i => c ∈ (w i).resp)

structure Graph where
  count : Nat
  out : V → List (V × Mark)

structure Round where
  rank : V → Nat
  missing : Nat → Nat
  keep : List V

def closed (g : Graph) (d : List V) : Bool :=
  d.all fun v => (g.out v).all fun e => d.contains e.1

def cuts (g : Graph) (d : List V) (a : Round) : Bool :=
  d.all fun v => (g.out v).all fun e =>
    let c := a.missing (a.rank v)
    !d.contains e.1 || decide (a.rank e.1 < a.rank v) ||
    (a.rank e.1 == a.rank v && decide (c < g.count) && !e.2.resp.contains c &&
      (e.2.req.contains c || a.keep.contains v))

def reject (g : Graph) (d : List V) : List Round → Bool
  | [] => d.isEmpty
  | a::rest => cuts g d a && reject g a.keep rest

def Path (g : Graph) (x : Nat → V) (w : Nat → Mark) :=
  ∀ i, (x (i+1),w i) ∈ g.out (x i)

-- Shifting a run to a suffix preserves all Streett pairs.
theorem shift {n w} (h : Fair n w) (k : Nat) : Fair n (fun i => w (k+i)) := by
  intro c hc req i
  have often : Inf (fun i => c ∈ (w i).req) := by
    intro j
    obtain ⟨t,ht,r⟩ := req j
    exact ⟨k+t,by omega,r⟩
  obtain ⟨j,hj,r⟩ := h c hc often (k+i)
  refine ⟨j-k,by omega,?_⟩
  simpa [Nat.add_sub_of_le (show k ≤ j by omega)] using r

theorem eliminate {g : Graph} {d : List V} {rs : List Round}
    (ok : reject g d rs) (x : Nat → V) (w : Nat → Mark)
    (path : Path g x w) (inside : ∀ i, x i ∈ d) (fair : Fair g.count w) : False := by
  induction rs generalizing d x w with
  | nil =>
    simp [reject] at ok
    simpa [ok] using inside 0
  | cons a rest ih =>
    simp only [reject,Bool.and_eq_true] at ok
    obtain ⟨step,tail⟩ := ok
    simp [cuts,List.all_eq_true] at step
    have rule (i : Nat) := step _ _ (inside i) _ _ _ (path i)
    have mono : ∀ i, a.rank (x (i+1)) ≤ a.rank (x i) := by
      intro i
      rcases rule i with (out|lt)|⟨⟨⟨eq,_⟩,_⟩,_⟩
      · exact False.elim (out (inside _))
      · exact Nat.le_of_lt lt
      · exact Nat.le_of_eq eq
    obtain ⟨k,flat⟩ := stabilizes (fun i => a.rank (x i)) mono
    let c := a.missing (a.rank (x k))
    have permanent (i : Nat) (hi : k ≤ i) :
        c < g.count ∧ c ∉ (w i).resp ∧ (c ∈ (w i).req ∨ x i ∈ a.keep) := by
      have h₁ := flat i hi
      have h₂ := flat (i+1) (Nat.le_succ_of_le hi)
      rcases rule i with (out|lt)|⟨⟨⟨_,hc⟩,no⟩,mem⟩
      · exact False.elim (out (inside _))
      · change a.rank (x (i+1)) < a.rank (x i) at lt
        omega
      · unfold c
        rw [← h₁]
        exact ⟨hc,no,mem⟩
    have rare : ¬ Inf (fun i => c ∈ (w i).req) := by
      intro h
      obtain ⟨i,hi,r⟩ := fair c (permanent k (Nat.le_refl _)).1 h k
      exact (permanent i hi).2.1 r
    unfold Inf at rare
    obtain ⟨j,hj⟩ := Classical.not_forall.mp rare
    let b := k+j
    apply ih tail (fun i => x (b+i)) (fun i => w (b+i)) (fun i => path (b+i)) _ (shift fair b)
    intro i
    exact (permanent (b+i) (by unfold b; omega)).2.2.resolve_left
      (fun req => hj ⟨b+i,by unfold b; omega,req⟩)

theorem noFair {g : Graph} {d : List V} {rs : List Round}
    (cl : closed g d) (ok : reject g d rs) (x : Nat → V) (w : Nat → Mark)
    (init : x 0 ∈ d) (path : Path g x w) : ¬ Fair g.count w := by
  simp [closed,List.all_eq_true] at cl
  apply eliminate ok x w path
  intro i
  induction i with
  | zero => exact init
  | succ i ih => exact cl _ _ ih _ _ _ (path i)
end Certificate.Streett
