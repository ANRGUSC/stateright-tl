import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range
/-!
# Path-based strongly connected components, abstractly

The state of the search over natural numbers and an invariant that every
transition preserves. No Rust here. `pend` lists visited nodes without a
component in order of discovery, `bound` cuts it into runs whose members reach
each other, and `call` is the current path.
-/

namespace Scc

/-- A graph in compressed rows with a set of active nodes. -/
structure Gr where
  row : ℕ → ℕ
  dst : ℕ → ℕ
  act : ℕ → Prop
  n : ℕ
  mono : ∀ u < n, row u ≤ row (u + 1)
  target : ∀ u < n, ∀ k, row u ≤ k → k < row (u + 1) → dst k < n

variable (G : Gr)

/-- An edge between active nodes. -/
def Gr.Edge (u w : ℕ) : Prop :=
  u < G.n ∧ G.act u ∧ G.act w ∧ ∃ k, G.row u ≤ k ∧ k < G.row (u + 1) ∧ G.dst k = w

/-- Reachability through active nodes. -/
def Gr.Reach : ℕ → ℕ → Prop := Relation.ReflTransGen G.Edge

variable {G}

theorem Gr.Reach.refl (u : ℕ) : G.Reach u u := Relation.ReflTransGen.refl
theorem Gr.Reach.trans {u v w : ℕ} (h1 : G.Reach u v) (h2 : G.Reach v w) : G.Reach u w :=
  Relation.ReflTransGen.trans h1 h2
theorem Gr.Edge.reach {u v : ℕ} (h : G.Edge u v) : G.Reach u v := Relation.ReflTransGen.single h

theorem Gr.row_le {u v : ℕ} (h : u ≤ v) (hv : v ≤ G.n) : G.row u ≤ G.row v := by
  induction v, h using Nat.le_induction with
  | base => exact le_rfl
  | succ v h ih => exact (ih (by omega)).trans (G.mono v (by omega))

/-- An edge number determines its source. -/
theorem Gr.source_unique {u v k : ℕ} (hu : u < G.n) (hv : v < G.n) (h1 : G.row u ≤ k)
    (h2 : k < G.row (u + 1)) (h3 : G.row v ≤ k) (h4 : k < G.row (v + 1)) : u = v := by
  rcases lt_trichotomy u v with h | h | h
  · have := G.row_le (show u + 1 ≤ v from h) hv.le; omega
  · exact h
  · have := G.row_le (show v + 1 ≤ u from h) hu.le; omega

structure St where
  pos : ℕ → ℕ
  done : ℕ → Prop
  label : ℕ → ℕ
  cur : ℕ → ℕ
  pend : ℕ → ℕ
  np : ℕ
  bound : ℕ → ℕ
  nb : ℕ
  call : ℕ → ℕ
  nc : ℕ

/-- The invariant. Edges in `ex` have been taken from their row but not yet dealt with. -/
structure Inv (G : Gr) (ex : ℕ → Prop) (s : St) : Prop where
  pend_ok : ∀ i < s.np, G.act (s.pend i) ∧ s.pend i < G.n ∧ ¬ s.done (s.pend i) ∧
    s.pos (s.pend i) = i + 1
  pos_ok : ∀ v < G.n, s.pos v ≠ 0 → s.done v ∨ (s.pos v ≤ s.np ∧ s.pend (s.pos v - 1) = v)
  done_ok : ∀ v < G.n, s.done v → G.act v ∧ s.pos v ≠ 0
  bound_lt : ∀ j < s.nb, s.bound j < s.np
  bound_mono : ∀ i j, i < j → j < s.nb → s.bound i < s.bound j
  bound_zero : 0 < s.np → 0 < s.nb ∧ s.bound 0 = 0
  call_ok : ∀ j < s.nc, s.call j < G.n ∧ ¬ s.done (s.call j) ∧ s.pos (s.call j) ≠ 0
  call_mono : ∀ i j, i < j → j < s.nc → s.pos (s.call i) < s.pos (s.call j)
  bound_call : ∀ j < s.nb, ∃ i < s.nc, s.call i = s.pend (s.bound j)
  cur_ok : ∀ v < G.n, s.pos v ≠ 0 → G.row v ≤ s.cur v ∧ s.cur v ≤ G.row (v + 1)
  finished : ∀ i < s.np, (∀ j < s.nc, s.call j ≠ s.pend i) →
    s.cur (s.pend i) = G.row (s.pend i + 1)
  explored : ∀ i < s.np, ∀ k, G.row (s.pend i) ≤ k → k < s.cur (s.pend i) → ¬ ex k →
    G.act (G.dst k) → s.done (G.dst k) ∨ (s.pos (G.dst k) ≠ 0 ∧
      ∀ j < s.nb, s.bound j ≤ i → s.bound j ≤ s.pos (G.dst k) - 1)
  closed : ∀ u w, s.done u → G.Edge u w → s.done w
  forward : ∀ i j, i ≤ j → j < s.np → G.Reach (s.pend i) (s.pend j)
  back : ∀ i j, i ≤ j → j < s.np → (∀ b < s.nb, s.bound b ≤ j → s.bound b ≤ i) →
    G.Reach (s.pend j) (s.pend i)
  label_ok : ∀ u < G.n, s.done u → s.label u < G.n ∧ s.done (s.label u) ∧
    G.Reach u (s.label u) ∧ G.Reach (s.label u) u
  label_eq : ∀ u w, u < G.n → w < G.n → s.done u → s.done w → G.Reach u w → G.Reach w u →
    s.label u = s.label w

namespace Inv
variable {ex : ℕ → Prop} {s : St}

theorem done_reach (h : Inv G ex s) {u w : ℕ} (hu : s.done u) (r : G.Reach u w) : s.done w := by
  induction r with
  | refl => exact hu
  | tail _ e ih => exact h.closed _ _ ih e

theorem pend_inj (h : Inv G ex s) {i j : ℕ} (hi : i < s.np) (hj : j < s.np)
    (e : s.pend i = s.pend j) : i = j := by
  have h1 := (h.pend_ok i hi).2.2.2
  have h2 := (h.pend_ok j hj).2.2.2
  rw [e] at h1; omega

/-- A call entry is pending. -/
theorem call_pend (h : Inv G ex s) {j : ℕ} (hj : j < s.nc) :
    s.pos (s.call j) ≤ s.np ∧ s.pend (s.pos (s.call j) - 1) = s.call j := by
  obtain ⟨h1, h2, h3⟩ := h.call_ok j hj
  exact (h.pos_ok _ h1 h3).resolve_left h2

/-- No run starts after the top of the path. -/
theorem bound_le_top (h : Inv G ex s) (hc : 0 < s.nc) {j : ℕ} (hj : j < s.nb) :
    s.bound j + 1 ≤ s.pos (s.call (s.nc - 1)) := by
  obtain ⟨i, hi, e⟩ := h.bound_call j hj
  have h1 := (h.pend_ok _ (h.bound_lt j hj)).2.2.2
  rw [← e] at h1
  rcases Nat.lt_or_ge i (s.nc - 1) with hlt | hge
  · have := h.call_mono i (s.nc - 1) hlt (by omega); omega
  · have : i = s.nc - 1 := by omega
    subst this; omega

/-- Every pending node reaches the top of the path. -/
theorem reach_top (h : Inv G ex s) (hc : 0 < s.nc) {i : ℕ} (hi : i < s.np) :
    G.Reach (s.pend i) (s.call (s.nc - 1)) := by
  obtain ⟨h1, h2⟩ := h.call_pend (show s.nc - 1 < s.nc by omega)
  have h3 := (h.call_ok (s.nc - 1) (by omega)).2.2
  rw [← h2]
  rcases Nat.lt_or_ge i (s.pos (s.call (s.nc - 1))) with hlt | hge
  · exact h.forward _ _ (by omega) (by omega)
  · refine h.back _ _ (by omega) hi (fun b hb _ => ?_)
    have := h.bound_le_top hc hb; omega

theorem nb_pos (h : Inv G ex s) (hc : 0 < s.nc) : 0 < s.nb := by
  have := h.call_pend (show s.nc - 1 < s.nc by omega)
  have h3 := (h.call_ok (s.nc - 1) (by omega)).2.2
  exact (h.bound_zero (by omega)).1

theorem last_bound (h : Inv G ex s) {b : ℕ} (hb : b < s.nb) : s.bound b ≤ s.bound (s.nb - 1) := by
  rcases Nat.lt_or_ge b (s.nb - 1) with hlt | hge
  · exact (h.bound_mono b _ hlt (by omega)).le
  · have : b = s.nb - 1 := by omega
    subst this; exact le_rfl

/-- Take the next edge of the top node. -/
theorem advance (h : Inv G (fun _ => False) s) (hc : 0 < s.nc)
    (hk : s.cur (s.call (s.nc - 1)) < G.row (s.call (s.nc - 1) + 1)) :
    Inv G (fun k => k = s.cur (s.call (s.nc - 1)))
      { s with cur := fun v => if v = s.call (s.nc - 1) then s.cur v + 1 else s.cur v } := by
  set u := s.call (s.nc - 1) with hu
  have ht := h.call_ok (s.nc - 1) (by omega)
  refine { h with cur_ok := ?_, finished := ?_, explored := ?_ }
  · intro v hv hp
    have := h.cur_ok v hv hp
    simp only []
    split
    · subst v; omega
    · exact this
  · intro i hi hn
    have hne : s.pend i ≠ u := fun e => hn (s.nc - 1) (by simp only []; omega) (by rw [e])
    simp only [hne, ite_false]
    exact h.finished i hi hn
  · intro i hi k h1 h2 h3 h4
    refine h.explored i hi k h1 ?_ not_false h4
    simp only [] at h2
    split at h2
    · rename_i e; rw [e] at h2 ⊢; omega
    · exact h2

/-- The edge leads to an inactive node or a finished component. -/
theorem skip {k : ℕ} (h : Inv G (fun x => x = k) s) (hk : G.act (G.dst k) → s.done (G.dst k)) :
    Inv G (fun _ => False) s := by
  refine { h with explored := ?_ }
  intro i hi k' h1 h2 _ h4
  by_cases e : k' = k
  · subst e; exact Or.inl (hk h4)
  · exact h.explored i hi k' h1 h2 e h4

/-- Visit a new node, as a root or along an edge from the top node. -/
def enter (G : Gr) (s : St) (v : ℕ) : St where
  pos := fun x => if x = v then s.np + 1 else s.pos x
  done := s.done
  label := s.label
  cur := fun x => if x = v then G.row v else s.cur x
  pend := fun i => if i = s.np then v else s.pend i
  np := s.np + 1
  bound := fun j => if j = s.nb then s.np else s.bound j
  nb := s.nb + 1
  call := fun j => if j = s.nc then v else s.call j
  nc := s.nc + 1

theorem enter_inv {v : ℕ} (h : Inv G ex s) (hv : v < G.n) (ha : G.act v) (hp : s.pos v = 0)
    (hex : ∀ k, ex k → G.dst k = v)
    (from_top : s.np = 0 ∨ (0 < s.nc ∧ G.Edge (s.call (s.nc - 1)) v)) :
    Inv G (fun _ => False) (enter G s v) := by
  have hnd : ¬ s.done v := fun hd => (h.done_ok v hv hd).2 hp
  have hpv : ∀ i < s.np, s.pend i ≠ v := by
    intro i hi e; have := (h.pend_ok i hi).2.2.2; rw [e] at this; omega
  have hcv : ∀ j < s.nc, s.call j ≠ v := by
    intro j hj e; have := (h.call_ok j hj).2.2; rw [e] at this; exact this hp
  have rv : ∀ i < s.np, G.Reach (s.pend i) v := by
    intro i hi
    rcases from_top with h0 | ⟨hc, e⟩
    · omega
    · exact (h.reach_top hc hi).trans e.reach
  constructor
  · intro i hi
    simp only [enter] at hi ⊢
    by_cases e : i = s.np
    · subst e; simp [ha, hv, hnd]
    · have hi' : i < s.np := by omega
      simp only [e, ite_false, hpv i hi']
      exact h.pend_ok i hi'
  · intro x hx hx0
    simp only [enter] at hx0 ⊢
    by_cases e : x = v
    · subst e; right; simp
    · simp only [e, ite_false] at hx0 ⊢
      rcases h.pos_ok x hx hx0 with h1 | ⟨h1, h2⟩
      · exact Or.inl h1
      · right
        refine ⟨by omega, ?_⟩
        rw [ite_eq_right (by omega)]; exact h2
  · intro x hx hd
    have := h.done_ok x hx hd
    simp only [enter]
    refine ⟨this.1, ?_⟩
    split
    · omega
    · exact this.2
  · intro j hj
    simp only [enter] at hj ⊢
    split
    · omega
    · have := h.bound_lt j (by omega); omega
  · intro i j hij hj
    simp only [enter] at hj ⊢
    rw [ite_eq_right (show i ≠ s.nb by omega)]
    split
    · exact h.bound_lt i (by omega)
    · exact h.bound_mono i j hij (by omega)
  · intro _
    simp only [enter]
    refine ⟨by omega, ?_⟩
    split
    · by_contra hne
      have := (h.bound_zero (by omega)).1
      omega
    · rcases Nat.eq_zero_or_pos s.np with h0 | h0
      · have := h.bound_lt 0 (by omega); omega
      · exact (h.bound_zero h0).2
  · intro j hj
    simp only [enter] at hj ⊢
    by_cases e : j = s.nc
    · simp [e, hv, hnd]
    · have hj' : j < s.nc := by omega
      simp only [e, ite_false, hcv j hj']
      exact h.call_ok j hj'
  · intro i j hij hj
    simp only [enter] at hj ⊢
    have hi : i < s.nc := by omega
    rw [ite_eq_right (show i ≠ s.nc by omega), ite_eq_right (hcv i hi)]
    split
    · have := (h.call_pend hi).1; simp; omega
    · rw [ite_eq_right (hcv j (by omega))]
      exact h.call_mono i j hij (by omega)
  · intro j hj
    simp only [enter] at hj ⊢
    by_cases e : j = s.nb
    · exact ⟨s.nc, by omega, by simp [e]⟩
    · obtain ⟨i, hi, he⟩ := h.bound_call j (by omega)
      have := h.bound_lt j (by omega)
      refine ⟨i, by omega, ?_⟩
      rw [ite_eq_right (by omega), ite_eq_right e, ite_eq_right (by omega)]; exact he
  · intro x hx hx0
    simp only [enter] at hx0 ⊢
    by_cases e : x = v
    · subst e; simp [G.mono x hx]
    · simp only [e, ite_false] at hx0 ⊢
      exact h.cur_ok x hx hx0
  · intro i hi hn
    simp only [enter] at hi hn ⊢
    by_cases e : i = s.np
    · exact absurd (by simp [e]) (hn s.nc (by omega))
    · have hi' : i < s.np := by omega
      simp only [e, ite_false, hpv i hi'] at hn ⊢
      refine h.finished i hi' (fun j hj he => hn j (by omega) ?_)
      rw [ite_eq_right (by omega)]; exact he
  · intro i hi k h1 h2 _ h4
    simp only [enter] at hi h1 h2 ⊢
    by_cases e : i = s.np
    · simp only [e, ite_true] at h1 h2; omega
    · have hi' : i < s.np := by omega
      simp only [e, ite_false, hpv i hi'] at h1 h2
      by_cases hw : G.dst k = v
      · right
        simp only [hw, ite_true]
        exact ⟨by omega, fun j _ hb => by omega⟩
      · rcases h.explored i hi' k h1 h2 (fun hx => hw (hex k hx)) h4 with h5 | ⟨h5, h6⟩
        · exact Or.inl h5
        · right
          simp only [hw, ite_false]
          refine ⟨h5, fun j hj hb => ?_⟩
          split at hb
          · omega
          · rename_i hne
            rw [ite_eq_right hne]; exact h6 j (by omega) hb
  · exact h.closed
  · intro i j hij hj
    simp only [enter] at hj ⊢
    by_cases ej : j = s.np
    · simp only [ej, ite_true]
      split
      · exact Gr.Reach.refl _
      · exact rv i (by omega)
    · rw [ite_eq_right (by omega), ite_eq_right ej]
      exact h.forward i j hij (by omega)
  · intro i j hij hj hb
    simp only [enter] at hj hb ⊢
    by_cases ej : j = s.np
    · have := hb s.nb (by omega) (by simp [ej])
      simp only [ite_true] at this
      rw [show i = j by omega]; exact Gr.Reach.refl _
    · rw [ite_eq_right (show i ≠ s.np by omega), ite_eq_right ej]
      refine h.back i j hij (by omega) (fun b hb' hle => ?_)
      have := hb b (by omega)
      rw [ite_eq_right (by omega)] at this
      exact this hle
  · exact h.label_ok
  · exact h.label_eq

/-- Drop the last boundary because the top node reaches a node before it. -/
theorem merge_step {at' : ℕ} (h : Inv G ex s) (hc : 0 < s.nc) (hat : at' < s.np)
    (hr : G.Reach (s.call (s.nc - 1)) (s.pend at')) (hb : at' < s.bound (s.nb - 1)) :
    2 ≤ s.nb ∧ Inv G ex { s with nb := s.nb - 1 } := by
  have hnb := h.nb_pos hc
  have h2 : 2 ≤ s.nb := by
    by_contra hne
    have : s.nb - 1 = 0 := by omega
    rw [this, (h.bound_zero (by omega)).2] at hb; omega
  refine ⟨h2, { h with
    bound_lt := ?_, bound_mono := ?_, bound_zero := ?_, bound_call := ?_, explored := ?_, back := ?_ }⟩
  · intro j hj; exact h.bound_lt j (by simp only [] at hj; omega)
  · intro i j hij hj; exact h.bound_mono i j hij (by simp only [] at hj; omega)
  · intro hp; exact ⟨by simp only []; omega, (h.bound_zero hp).2⟩
  · intro j hj; exact h.bound_call j (by simp only [] at hj; omega)
  · intro i hi k h1 h2' h3 h4
    rcases h.explored i hi k h1 h2' h3 h4 with h5 | ⟨h5, h6⟩
    · exact Or.inl h5
    · exact Or.inr ⟨h5, fun j hj => h6 j (by simp only [] at hj; omega)⟩
  · intro i j hij hj hh
    simp only [] at hh hj ⊢
    by_cases hcase : ∀ b < s.nb, s.bound b ≤ j → s.bound b ≤ i
    · exact h.back i j hij hj hcase
    · push Not at hcase
      obtain ⟨b, hb1, hb2, hb3⟩ := hcase
      have e : b = s.nb - 1 := by
        by_contra hne; have := hh b (by omega) hb2; omega
      subst e
      -- j reaches the top, the top reaches at', and at' reaches i
      refine ((h.reach_top hc hj).trans hr).trans ?_
      rcases Nat.lt_or_ge i at' with hlt | hge
      · refine h.back i at' hlt.le hat (fun b hb4 hb5 => ?_)
        have hne : b ≠ s.nb - 1 := by rintro rfl; omega
        exact hh b (by omega) (by omega)
      · exact h.forward _ _ hge (by omega)

/-- After merging, the returning edge is dealt with. -/
theorem merged {k : ℕ} (h : Inv G (fun x => x = k) s) (hc : 0 < s.nc)
    (hw : s.pos (G.dst k) ≠ 0) (hb : s.bound (s.nb - 1) ≤ s.pos (G.dst k) - 1) :
    Inv G (fun _ => False) s := by
  refine { h with explored := ?_ }
  intro i hi k' h1 h2 _ h4
  by_cases e : k' = k
  · subst e
    exact Or.inr ⟨hw, fun j hj _ => (h.last_bound hj).trans hb⟩
  · exact h.explored i hi k' h1 h2 e h4

/-- The top node is finished but does not start the last run. -/
theorem leave (h : Inv G (fun _ => False) s) (hc : 0 < s.nc)
    (hf : s.cur (s.call (s.nc - 1)) = G.row (s.call (s.nc - 1) + 1))
    (hne : s.pos (s.call (s.nc - 1)) ≠ s.bound (s.nb - 1) + 1) :
    Inv G (fun _ => False) { s with nc := s.nc - 1 } := by
  have hnb := h.nb_pos hc
  refine { h with call_ok := ?_, call_mono := ?_, bound_call := ?_, finished := ?_ }
  · intro j hj; exact h.call_ok j (by simp only [] at hj; omega)
  · intro i j hij hj; exact h.call_mono i j hij (by simp only [] at hj; omega)
  · intro j hj
    obtain ⟨i, hi, e⟩ := h.bound_call j hj
    refine ⟨i, ?_, e⟩
    simp only []
    by_contra hcon
    have : i = s.nc - 1 := by omega
    subst this
    have h1 := (h.pend_ok _ (h.bound_lt j hj)).2.2.2
    rw [← e] at h1
    have h2 := h.bound_le_top hc (show s.nb - 1 < s.nb by omega)
    have h3 := h.last_bound hj
    omega
  · intro i hi hn
    simp only [] at hn
    by_cases e : s.pend i = s.call (s.nc - 1)
    · simp only [e]; exact hf
    · refine h.finished i hi (fun j hj he => ?_)
      rcases Nat.lt_or_ge j (s.nc - 1) with hlt | hge
      · exact hn j hlt he
      · have : j = s.nc - 1 := by omega
        subst this; exact e he.symm

/-- The last run is a component. -/
def close (s : St) (b v : ℕ) (done : ℕ → Prop) (label : ℕ → ℕ) : St :=
  { s with done := done, label := label, np := b, nb := s.nb - 1, nc := s.nc - 1 }

theorem close_inv {done' : ℕ → Prop} {label' : ℕ → ℕ} (h : Inv G (fun _ => False) s) (hc : 0 < s.nc)
    (hf : s.cur (s.call (s.nc - 1)) = G.row (s.call (s.nc - 1) + 1))
    (he : s.pos (s.call (s.nc - 1)) = s.bound (s.nb - 1) + 1)
    (hd : ∀ x, done' x ↔ s.done x ∨ ∃ i, s.bound (s.nb - 1) ≤ i ∧ i < s.np ∧ s.pend i = x)
    (hl1 : ∀ i, s.bound (s.nb - 1) ≤ i → i < s.np → label' (s.pend i) = s.call (s.nc - 1))
    (hl2 : ∀ x, (∀ i, s.bound (s.nb - 1) ≤ i → i < s.np → s.pend i ≠ x) → label' x = s.label x) :
    Inv G (fun _ => False) (close s (s.bound (s.nb - 1)) (s.call (s.nc - 1)) done' label') := by
  have hnb := h.nb_pos hc
  set b := s.bound (s.nb - 1) with hbdef
  set u := s.call (s.nc - 1) with hudef
  have hbn : b < s.np := h.bound_lt _ (by omega)
  have hub : s.pend b = u := by
    have := (h.call_pend (show s.nc - 1 < s.nc by omega)).2
    rw [← hudef, he] at this; simpa using this
  -- nodes before the run stay as they were
  have keep : ∀ i < b, ¬ done' (s.pend i) := by
    intro i hi
    rw [hd]; rintro (h1 | ⟨j, h1, h2, h3⟩)
    · exact (h.pend_ok i (by omega)).2.2.1 h1
    · have := h.pend_inj h2 (by omega) h3; omega
  have old : ∀ x, s.done x → ∀ i, b ≤ i → i < s.np → s.pend i ≠ x := by
    intro x hx i _ hi e; exact (h.pend_ok i hi).2.2.1 (e ▸ hx)
  have fin : ∀ i, b ≤ i → i < s.np → s.cur (s.pend i) = G.row (s.pend i + 1) := by
    intro i h1 h2
    by_cases e : s.pend i = u
    · rw [e]; exact hf
    · refine h.finished i h2 (fun j hj ej => ?_)
      have h3 := (h.pend_ok i h2).2.2.2
      rw [← ej] at h3
      rcases Nat.lt_or_ge j (s.nc - 1) with hlt | hge
      · have := h.call_mono j (s.nc - 1) hlt (by omega); rw [← hudef, he] at this; omega
      · have : j = s.nc - 1 := by omega
        subst this; exact e ej.symm
  have mutual_ : ∀ i, b ≤ i → i < s.np → G.Reach (s.pend i) u ∧ G.Reach u (s.pend i) := by
    intro i h1 h2
    rw [← hub]
    exact ⟨h.back b i h1 h2 (fun j hj _ => h.last_bound hj), h.forward b i h1 h2⟩
  have closed' : ∀ x w, done' x → G.Edge x w → done' w := by
    intro x w hx e
    rw [hd] at hx ⊢
    rcases hx with hx | ⟨i, h1, h2, rfl⟩
    · exact Or.inl (h.closed _ _ hx e)
    · obtain ⟨e1, e2, e3, k, e4, e5, rfl⟩ := e
      rcases h.explored i h2 k e4 (by rw [fin i h1 h2]; exact e5) not_false e3 with h5 | ⟨h5, h6⟩
      · exact Or.inl h5
      · have h7 := h6 (s.nb - 1) (by omega) h1
        rcases h.pos_ok _ (G.target _ e1 k e4 e5) h5 with h8 | ⟨h8, h9⟩
        · exact Or.inl h8
        · exact Or.inr ⟨_, h7, by omega, h9⟩
  constructor
  · intro i hi
    simp only [close] at hi ⊢
    have := h.pend_ok i (by omega)
    exact ⟨this.1, this.2.1, keep i hi, this.2.2.2⟩
  · intro v hv hp
    simp only [close] at hp ⊢
    rcases h.pos_ok v hv hp with h1 | ⟨h1, h2⟩
    · exact Or.inl ((hd v).mpr (Or.inl h1))
    · rcases Nat.lt_or_ge (s.pos v - 1) b with hlt | hge
      · exact Or.inr ⟨by omega, h2⟩
      · exact Or.inl ((hd v).mpr (Or.inr ⟨_, hge, by omega, h2⟩))
  · intro v hv hx
    simp only [close] at hx ⊢
    rcases (hd v).mp hx with h1 | ⟨i, _, h2, rfl⟩
    · exact h.done_ok v hv h1
    · have := h.pend_ok i h2; exact ⟨this.1, by omega⟩
  · intro j hj
    simp only [close] at hj ⊢
    exact h.bound_mono j (s.nb - 1) (by omega) (by omega)
  · intro i j hij hj; exact h.bound_mono i j hij (by simp only [close] at hj; omega)
  · intro hp
    simp only [close] at hp ⊢
    have h0 := (h.bound_zero (by omega)).2
    refine ⟨?_, h0⟩
    by_contra hcon
    have : s.nb - 1 = 0 := by omega
    rw [hbdef, this, h0] at hp; omega
  · intro j hj
    simp only [close] at hj ⊢
    have h1 := h.call_ok j (by omega)
    have h2 := h.call_mono j (s.nc - 1) (by omega) (by omega)
    rw [← hudef, he] at h2
    have h3 := (h.call_pend (show j < s.nc by omega)).2
    refine ⟨h1.1, ?_, h1.2.2⟩
    rw [← h3]; exact keep _ (by omega)
  · intro i j hij hj; exact h.call_mono i j hij (by simp only [close] at hj; omega)
  · intro j hj
    simp only [close] at hj ⊢
    obtain ⟨i, hi, e⟩ := h.bound_call j (by omega)
    refine ⟨i, ?_, e⟩
    by_contra hcon
    have : i = s.nc - 1 := by omega
    subst this
    have h1 := (h.pend_ok _ (h.bound_lt j (by omega))).2.2.2
    rw [← e, ← hudef, he] at h1
    have := h.bound_mono j (s.nb - 1) (by omega) (by omega)
    omega
  · exact h.cur_ok
  · intro i hi hn
    simp only [close] at hi hn ⊢
    refine h.finished i (by omega) (fun j hj ej => ?_)
    rcases Nat.lt_or_ge j (s.nc - 1) with hlt | hge
    · exact hn j hlt ej
    · have : j = s.nc - 1 := by omega
      subst this
      rw [← hudef, ← hub] at ej
      have := h.pend_inj hbn (by omega) ej; omega
  · intro i hi k h1 h2 h3 h4
    simp only [close] at hi h1 h2 ⊢
    rcases h.explored i (by omega) k h1 h2 h3 h4 with h5 | ⟨h5, h6⟩
    · exact Or.inl ((hd _).mpr (Or.inl h5))
    · exact Or.inr ⟨h5, fun j hj => h6 j (by omega)⟩
  · exact closed'
  · intro i j hij hj; exact h.forward i j hij (by simp only [close] at hj; omega)
  · intro i j hij hj hh
    simp only [close] at hj hh ⊢
    refine h.back i j hij (by omega) (fun x hx hle => ?_)
    rcases Nat.lt_or_ge x (s.nb - 1) with hlt | hge
    · exact hh x hlt hle
    · have : x = s.nb - 1 := by omega
      subst this; omega
  · intro x hx hdx
    simp only [close] at hdx ⊢
    rcases (hd x).mp hdx with h1 | ⟨i, h1, h2, rfl⟩
    · obtain ⟨l1, l2, l3⟩ := h.label_ok x hx h1
      rw [hl2 x (old x h1)]
      exact ⟨l1, (hd _).mpr (Or.inl l2), l3⟩
    · rw [hl1 i h1 h2]
      exact ⟨(h.call_ok _ (by omega)).1, (hd _).mpr (Or.inr ⟨b, le_rfl, hbn, hub⟩), mutual_ i h1 h2⟩
  · intro x w hx hw hdx hdw r1 r2
    simp only [close] at hdx hdw ⊢
    rcases (hd x).mp hdx with h1 | ⟨i, h1, h2, rfl⟩ <;>
      rcases (hd w).mp hdw with h3 | ⟨j, h3, h4, rfl⟩
    · rw [hl2 x (old x h1), hl2 w (old w h3)]; exact h.label_eq x w hx hw h1 h3 r1 r2
    · exact absurd (h.done_reach h1 r1) (h.pend_ok j h4).2.2.1
    · exact absurd (h.done_reach h3 r2) (h.pend_ok i h2).2.2.1
    · rw [hl1 i h1 h2, hl1 j h3 h4]

/-- With an empty path nothing is pending. -/
theorem idle (h : Inv G ex s) (hc : s.nc = 0) : s.np = 0 := by
  by_contra hne
  obtain ⟨h1, _⟩ := h.bound_zero (by omega)
  obtain ⟨i, hi, _⟩ := h.bound_call 0 h1
  omega

/-- The stacks fit in as many cells as there are nodes. -/
theorem np_le (h : Inv G ex s) : s.np ≤ G.n := by
  have : (Finset.range s.np).card ≤ (Finset.range G.n).card := by
    refine Finset.card_le_card_of_injOn s.pend (fun i hi => ?_) (fun i hi j hj e => ?_)
    · simp only [Finset.coe_range, Set.mem_Iio] at hi ⊢; exact (h.pend_ok i hi).2.1
    · simp only [Finset.coe_range, Set.mem_Iio] at hi hj; exact h.pend_inj hi hj e
  simpa using this

theorem nb_le (h : Inv G ex s) : s.nb ≤ s.np := by
  have key : ∀ j < s.nb, j ≤ s.bound j := by
    intro j
    induction j with
    | zero => intro _; omega
    | succ j ih => intro hj; have := ih (by omega); have := h.bound_mono j (j + 1) (by omega) hj; omega
  rcases Nat.eq_zero_or_pos s.nb with h0 | h0
  · omega
  · have := key (s.nb - 1) (by omega); have := h.bound_lt (s.nb - 1) (by omega); omega

theorem nc_le (h : Inv G ex s) : s.nc ≤ s.np := by
  have key : ∀ j < s.nc, j + 1 ≤ s.pos (s.call j) := by
    intro j
    induction j with
    | zero => intro hj; have := (h.call_ok 0 hj).2.2; omega
    | succ j ih => intro hj; have := ih (by omega); have := h.call_mono j (j + 1) (by omega) hj; omega
  rcases Nat.eq_zero_or_pos s.nc with h0 | h0
  · omega
  · have := key (s.nc - 1) (by omega); have := (h.call_pend (show s.nc - 1 < s.nc by omega)).1; omega

/-- There is room for a node that is not pending. -/
theorem np_lt (h : Inv G ex s) {v : ℕ} (hv : v < G.n) (hp : s.pos v = 0) : s.np < G.n := by
  by_contra hcon
  have : (Finset.range (s.np + 1)).card ≤ (Finset.range G.n).card := by
    refine Finset.card_le_card_of_injOn (fun i => if i = s.np then v else s.pend i)
      (fun i hi => ?_) (fun i hi j hj e => ?_)
    · simp only [Finset.coe_range, Set.mem_Iio] at hi ⊢
      split
      · exact hv
      · exact (h.pend_ok i (by omega)).2.1
    · simp only [Finset.coe_range, Set.mem_Iio] at hi hj
      have ne : ∀ i < s.np, s.pend i ≠ v := by
        intro i hi e; have := (h.pend_ok i hi).2.2.2; rw [e] at this; omega
      simp only [] at e
      split at e <;> split at e
      · omega
      · exact absurd e.symm (ne j (by omega))
      · exact absurd e (ne i (by omega))
      · exact h.pend_inj (by omega) (by omega) e
  simp only [Finset.card_range] at this; omega

end Inv
end Scc
