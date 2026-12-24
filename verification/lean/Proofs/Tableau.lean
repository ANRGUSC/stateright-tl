import Proofs.Numbering
/-!
Resolving a requirement set against a letter loses nothing: whatever the truth
values of all subformulas now and at the next position are, if they meet the
requirements then some resolved branch is met as well.
-/
open Aeneas Aeneas.Std Result Spec

attribute [-simp] List.getElem!_eq_getElem?_getD

namespace kernel.kernel

/-- Truth of every subformula at one position and at the next. -/
structure Moment where
  now : ℕ → Prop
  next : ℕ → Prop

/-- The equations between the two, one per operator. Constants and atoms are
settled by the letter. -/
def LocalAt (T : Moment) (i : ℕ) : Node → Prop
  | .Const _ | .Atom _ => True
  | .Not a => (T.now i ↔ ¬ T.now a.val)
  | .And a b => (T.now i ↔ T.now a.val ∧ T.now b.val)
  | .Or a b => (T.now i ↔ T.now a.val ∨ T.now b.val)
  | .Next a => (T.now i ↔ T.next a.val)
  | .Until a b => (T.now i ↔ T.now b.val ∨ (T.now a.val ∧ T.next i))
  | .Release a b => (T.now i ↔ T.now b.val ∧ (T.now a.val ∨ T.next i))

def Local (nodes : alloc.vec.Vec Node) (T : Moment) : Prop :=
  ∀ i < nodes.length, LocalAt T i nodes.val[i]!

/-- The eventuality of node `i` is pending and not met now. -/
def Unmet (T : Moment) (i : ℕ) : Node → Prop
  | .Until _ b => T.now i ∧ ¬ T.now b.val
  | .Release _ b => ¬ T.now i ∧ T.now b.val
  | _ => False

def Codes (v : alloc.vec.Vec U8) : Prop := ∀ i < v.length, dig v i ≤ 2

/-- The wanted values of a requirement set, or the known values of a letter, are right. -/
def Compat (v : alloc.vec.Vec U8) (P : ℕ → Prop) : Prop :=
  ∀ i < v.length, (dig v i = 1 → P i) ∧ (dig v i = 2 → ¬ P i)

/-- A letter covers at least constants and atoms. -/
structure LetterOk (nodes : alloc.vec.Vec Node) (L : alloc.vec.Vec U8) : Prop where
  length : L.length = nodes.length
  codes : Codes L
  covers : ∀ i < nodes.length, match nodes.val[i]! with
    | .Const _ | .Atom _ => dig L i ≠ 0
    | _ => True

def NodesOk (nodes : alloc.vec.Vec Node) (atoms : ℕ) : Prop :=
  ∀ i < nodes.length, NodeOk atoms i nodes.val[i]!

structure BranchOk (m : ℕ) (b : Branch) : Prop where
  pos : b.pos.val ≤ m
  now : b.now.length = m
  next : b.next.length = m
  defer : b.defer.length = m
  nowCodes : Codes b.now
  nextCodes : Codes b.next

/-- The moment meets everything the branch requires. -/
structure Good (nodes : alloc.vec.Vec Node) (T : Moment) (b : Branch) : Prop where
  now : Compat b.now T.now
  next : Compat b.next T.next
  defer : ∀ i < nodes.length, bit b.defer i → Unmet T i nodes.val[i]!

/-! ### Copies -/

theorem vec_clone {α : Type _} (inst : core.clone.Clone α) (h : ∀ x, inst.clone x = Result.ok x)
    (v : alloc.vec.Vec α) : alloc.vec.CloneVec.clone inst v ⦃ w => w = v ⦄ := by
  unfold alloc.vec.CloneVec.clone
  have := @Slice.clone_spec _ inst.clone v.slice (by intros; exact h _)
  step with this as ⟨s, hs⟩
  rw [← hs]

@[step] theorem clone_u8 (v : alloc.vec.Vec U8) :
    alloc.vec.CloneVec.clone core.clone.CloneU8 v ⦃ w => w = v ⦄ := vec_clone _ (fun _ => rfl) v
@[step] theorem clone_bool (v : alloc.vec.Vec Bool) :
    alloc.vec.CloneVec.clone core.clone.CloneBool v ⦃ w => w = v ⦄ := vec_clone _ (fun _ => rfl) v

@[step] theorem fork_spec (b : Branch) : fork b ⦃ r => r = b ⦄ := by
  unfold fork
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  step as ⟨z, hz⟩
  subst hx hy hz; rfl

/-! ### Requirements -/

@[step] theorem code_spec (v : Bool) :
    code v ⦃ c => c.val = (if v = true then 1 else 2) ⦄ := by
  unfold code; cases v <;> simp

theorem dig_set {v : alloc.vec.Vec U8} {i : Usize} {x : U8} {j : ℕ} (h : i.val < v.length) :
    dig (v.set i x) j = if j = i.val then x.val else dig v j := by
  simp only [dig, alloc.vec.Vec.set_val_eq, Vec.getElem!_set]
  by_cases e : j = i.val
  · subst e; rw [ite_eq_left ⟨rfl, h⟩, ite_eq_left rfl]
  · rw [ite_eq_right (by omega), ite_eq_right e]

@[step]
theorem want_spec (v : alloc.vec.Vec U8) (i : Usize) (value : Bool) (hi : i.val < v.length)
    (hc : Codes v) :
    want v i value ⦃ r w => w.length = v.length ∧ Codes w ∧
      ∀ P, Compat v P → (P i.val ↔ value = true) → r = true ∧ Compat w P ⦄ := by
  unfold want
  step as ⟨n, hn⟩
  step as ⟨o, ho⟩
  have hoc := hc i.val hi
  split
  · step as ⟨_, back, hb⟩
    subst hb
    refine ⟨vset_len _ _ _, fun j hj => ?_, fun P hP hv => fun j hj => ?_⟩
    · rw [vset_len] at hj; rw [dig_set hi]; split
      · rw [hn]; split <;> omega
      · exact hc j hj
    · rw [vset_len] at hj; rw [dig_set hi]; split
      · rename_i e; subst e; rw [hn]
        cases value <;> simp_all
      · exact hP j hj
  · have ho0 : o.val ≠ 0 := fun h => ‹¬ o = 0#u8› (Vec.uv_eq.mpr h)
    simp only [WP.spec_ok, WP.uncurry']
    refine ⟨by trivial, hc, fun P hP hv => ⟨?_, hP⟩⟩
    have := hP i.val hi
    simp only [decide_eq_true_eq, Vec.uv_eq, hn]
    have e : o.val = dig v i.val := by rw [ho]
    rw [e] at ho0 ⊢
    cases value <;> simp only [Bool.false_eq_true, iff_false, iff_true, ite_true, ite_false] at hv ⊢
    · by_contra hne; exact hv (this.1 (by omega))
    · by_contra hne; exact this.2 (by omega) hv

section
variable {nodes : alloc.vec.Vec Node} {L : alloc.vec.Vec U8} {atoms : ℕ}

@[step]
theorem need_spec (b : Branch) (i : Usize) (value : Bool) (hL : LetterOk nodes L)
    (hb : BranchOk nodes.length b) (hi : i.val < nodes.length) :
    need L b i value ⦃ r b' => BranchOk nodes.length b' ∧ b'.pos = b.pos ∧ b'.next = b.next ∧
      ∀ T : Moment, Compat L T.now → Good nodes T b → (T.now i.val ↔ value = true) →
        r = true ∧ Good nodes T b' ⦄ := by
  have h1 := hb.now
  have h2 := hL.length
  unfold need
  step as ⟨x, hx⟩
  have hxc := hL.codes i.val (by omega)
  split
  · step with want_spec b.now i value (by omega) hb.nowCodes as ⟨r, w, w1, w2, w3⟩
    refine ⟨⟨hb.pos, by simp only []; omega, hb.next, hb.defer, w2, hb.nextCodes⟩, fun T _ hg hv => ?_⟩
    obtain ⟨g1, g2⟩ := w3 T.now hg.now hv
    exact ⟨g1, g2, hg.next, hg.defer⟩
  · have hx0 : x.val ≠ 0 := fun h => ‹¬ x = 0#u8› (Vec.uv_eq.mpr h)
    step as ⟨n, hn⟩
    refine ⟨hb, fun T hT hg hv => ⟨?_, hg⟩⟩
    have := hT i.val (by omega)
    simp only [decide_eq_true_eq, Vec.uv_eq, hn]
    have e : x.val = dig L i.val := by rw [hx]
    rw [e] at hx0 ⊢
    cases value <;> simp only [Bool.false_eq_true, iff_false, iff_true, ite_true, ite_false] at hv ⊢
    · by_contra hne; exact hv (this.1 (by omega))
    · by_contra hne; exact this.2 (by omega) hv

/-- `work'` is `work` with at most one more branch. -/
def Added (m pos : ℕ) (work work' : alloc.vec.Vec Branch) : Prop :=
  work' = work ∨ ∃ w, work'.val = work.val ++ [w] ∧ BranchOk m w ∧ w.pos.val = pos

/-- The moment meets the branch that goes on or the one that was put aside. -/
def Split (nodes : alloc.vec.Vec Node) (T : Moment) (r : Bool) (b' : Branch)
    (work work' : alloc.vec.Vec Branch) : Prop :=
  (r = true ∧ Good nodes T b') ∨ ∃ w, work'.val = work.val ++ [w] ∧ Good nodes T w

@[step]
theorem both_spec (b : Branch) (l r : Usize) (value : Bool) (hL : LetterOk nodes L)
    (hb : BranchOk nodes.length b) (hl : l.val < nodes.length) (hr : r.val < nodes.length) :
    both L b l r value ⦃ o b' => BranchOk nodes.length b' ∧ b'.pos = b.pos ∧
      ∀ T : Moment, Compat L T.now → Good nodes T b → (T.now l.val ↔ value = true) →
        (T.now r.val ↔ value = true) → o = true ∧ Good nodes T b' ⦄ := by
  unfold both
  step with need_spec b l value hL hb hl as ⟨r1, b1, q1, q2, q3, q4⟩
  split
  · step with need_spec b1 r value hL q1 hr as ⟨r2, b2, p1, p2, p3, p4⟩
    refine ⟨p1, by rw [p2, q2], fun T hT hg h1 h2 => ?_⟩
    exact p4 T hT (q4 T hT hg h1).2 h2
  · simp only [WP.spec_ok, WP.uncurry']
    exact ⟨q1, q2, fun T hT hg h1 _ => absurd (q4 T hT hg h1).1 (by assumption)⟩

/-- If the letter does not grant a value then the moment does not have it. -/
theorem letter_denies {T : Moment} (hT : Compat L T.now) {l : ℕ} {x c : U8} {value : Bool}
    (hl : l < L.length) (hx : x.val = dig L l) (hc : c.val = if value = true then 1 else 2)
    (hv : ¬ (T.now l ↔ value = true)) : x ≠ c := by
  intro e
  have := hT l hl
  rw [e, hc] at hx
  cases value <;> simp only [Bool.false_eq_true, iff_false, iff_true, ite_true, ite_false] at hv hx
  · exact hv (this.2 hx.symm)
  · exact hv (this.1 hx.symm)

@[step]
theorem either_spec (b : Branch) (l r : Usize) (value : Bool) (work : alloc.vec.Vec Branch)
    (hL : LetterOk nodes L) (hb : BranchOk nodes.length b) (hl : l.val < nodes.length)
    (hr : r.val < nodes.length) (hw : work.length < 4000000000) :
    either L b l r value work ⦃ o b' work' => BranchOk nodes.length b' ∧ b'.pos = b.pos ∧
      Added nodes.length b.pos.val work work' ∧
      ∀ T : Moment, Compat L T.now → Good nodes T b →
        ((T.now l.val ↔ value = true) ∨ (T.now r.val ↔ value = true)) →
        Split nodes T o b' work work' ⦄ := by
  have h2 := hL.length
  unfold either
  step as ⟨x, hx⟩
  step as ⟨c, hc⟩
  have key : (if x != c then do
        let other ← fork b
        let (b1, other1) ← need L other r value
        if b1 then work.push other1 else Result.ok work
      else Result.ok work) ⦃ work' => Added nodes.length b.pos.val work work' ∧
        ∀ T : Moment, Compat L T.now → Good nodes T b → x ≠ c → (T.now r.val ↔ value = true) →
          ∃ w, work'.val = work.val ++ [w] ∧ Good nodes T w ⦄ := by
    split
    · step as ⟨o, ho⟩
      rw [ho]
      step with need_spec b r value hL hb hr as ⟨r1, b1, q1, q2, q3, q4⟩
      split
      · step as ⟨w, w1, w2⟩
        exact ⟨Or.inr ⟨b1, w1, q1, by rw [q2]⟩, fun T hT hg _ hv => ⟨b1, w1, (q4 T hT hg hv).2⟩⟩
      · simp only [WP.spec_ok]
        exact ⟨Or.inl rfl, fun T hT hg _ hv => absurd (q4 T hT hg hv).1 (by assumption)⟩
    · simp only [WP.spec_ok]
      refine ⟨Or.inl rfl, fun T _ _ hne _ => ?_⟩
      exact absurd hne (by simpa using ‹¬ (x != c) = true›)
  step with key as ⟨work', k1, k2⟩
  step with need_spec b l value hL hb hl as ⟨r1, b1, q1, q2, q3, q4⟩
  refine ⟨q1, q2, k1, fun T hT hg hv => ?_⟩
  by_cases h : T.now l.val ↔ value = true
  · exact Or.inl (q4 T hT hg h)
  · exact Or.inr (k2 T hT hg (letter_denies hT (l := l.val) (by omega) (by rw [hx]) hc h) (hv.resolve_left h))

@[step]
theorem until_spec (b : Branch) (i l r : Usize) (value : Bool) (work : alloc.vec.Vec Branch)
    (hL : LetterOk nodes L) (hb : BranchOk nodes.length b) (hi : i.val < nodes.length)
    (hl : l.val < nodes.length) (hr : r.val < nodes.length) (hw : work.length < 4000000000) :
    kernel.until L b i l r value work ⦃ o b' work' => BranchOk nodes.length b' ∧ b'.pos = b.pos ∧
      Added nodes.length b.pos.val work work' ∧
      ∀ T : Moment, Compat L T.now → Good nodes T b →
        ((T.now r.val ↔ value = true) ∨ ((T.now l.val ↔ value = true) ∧ (T.next i.val ↔ value = true) ∧
          Unmet T i.val nodes.val[i.val]!)) →
        Split nodes T o b' work work' ⦄ := by
  have h2 := hL.length
  unfold kernel.until
  step as ⟨x, hx⟩
  step as ⟨c, hc⟩
  have key : (if x != c then do
        let later ← fork b
        let (b1, later1) ← need L later l value
        if b1 then do
          let (b2, v) ← want later1.next i value
          if b2 then do
            let (_, back) ← later1.defer.index_mut_usize i
            let v1 := back true
            work.push { later1 with next := v, defer := v1 }
          else Result.ok work
        else Result.ok work
      else Result.ok work) ⦃ work' => Added nodes.length b.pos.val work work' ∧
        ∀ T : Moment, Compat L T.now → Good nodes T b → x ≠ c → (T.now l.val ↔ value = true) →
          (T.next i.val ↔ value = true) → Unmet T i.val nodes.val[i.val]! →
          ∃ w, work'.val = work.val ++ [w] ∧ Good nodes T w ⦄ := by
    split
    · step as ⟨o, ho⟩
      rw [ho]
      step with need_spec b l value hL hb hl as ⟨r1, b1, q1, q2, q3, q4⟩
      split
      · have l1 := q1.next
        have l2 := q1.defer
        step with want_spec b1.next i value (by omega) q1.nextCodes as ⟨r2, v, v1, v2, v3⟩
        split
        · step as ⟨_, back, hb'⟩
          subst hb'
          step as ⟨w, w1, w2⟩
          refine ⟨Or.inr ⟨_, w1, ⟨q1.pos, q1.now, by simp only []; omega, by simp only [vset_len]; exact l2,
            q1.nowCodes, v2⟩, by simp only [q2]⟩, fun T hT hg _ hv1 hv2 hu => ⟨_, w1, ?_⟩⟩
          obtain ⟨_, g⟩ := q4 T hT hg hv1
          refine ⟨g.now, (v3 T.next g.next hv2).2, fun j hj hd => ?_⟩
          simp only [bit, alloc.vec.Vec.set_val_eq, Vec.getElem!_set] at hd
          split at hd
          · rename_i e; rw [← e.1]; exact hu
          · exact g.defer j hj hd
        · simp only [WP.spec_ok]
          refine ⟨Or.inl rfl, fun T hT hg _ hv1 hv2 _ => ?_⟩
          exact absurd (v3 T.next (q4 T hT hg hv1).2.next hv2).1 (by assumption)
      · simp only [WP.spec_ok]
        exact ⟨Or.inl rfl, fun T hT hg _ hv _ _ => absurd (q4 T hT hg hv).1 (by assumption)⟩
    · simp only [WP.spec_ok]
      refine ⟨Or.inl rfl, fun T _ _ hne _ _ _ => ?_⟩
      exact absurd hne (by simpa using ‹¬ (x != c) = true›)
  step with key as ⟨work', k1, k2⟩
  step with need_spec b r value hL hb hr as ⟨r1, b1, q1, q2, q3, q4⟩
  refine ⟨q1, q2, k1, fun T hT hg hv => ?_⟩
  by_cases h : T.now r.val ↔ value = true
  · exact Or.inl (q4 T hT hg h)
  · obtain ⟨h3, h4, h5⟩ := hv.resolve_left h
    exact Or.inr (k2 T hT hg (letter_denies hT (l := r.val) (by omega) (by rw [hx]) hc h) h3 h4 h5)

@[step]
theorem release_spec (b : Branch) (i l r : Usize) (value : Bool) (work : alloc.vec.Vec Branch)
    (hL : LetterOk nodes L) (hb : BranchOk nodes.length b) (hi : i.val < nodes.length)
    (hl : l.val < nodes.length) (hr : r.val < nodes.length) (hw : work.length < 4000000000) :
    release L b i l r value work ⦃ o b' work' => BranchOk nodes.length b' ∧ b'.pos = b.pos ∧
      Added nodes.length b.pos.val work work' ∧
      ∀ T : Moment, Compat L T.now → Good nodes T b → (T.now r.val ↔ value = true) →
        ((T.now l.val ↔ value = true) ∨ (T.next i.val ↔ value = true)) →
        Split nodes T o b' work work' ⦄ := by
  have h2 := hL.length
  unfold release
  step with need_spec b r value hL hb hr as ⟨r0, b0, p1, p2, p3, p4⟩
  split
  · step as ⟨x, hx⟩
    step as ⟨c, hc⟩
    have key : (if x != c then do
          let later ← fork b0
          let (b3, v) ← want later.next i value
          if b3 then work.push { later with next := v } else Result.ok work
        else Result.ok work) ⦃ work' => Added nodes.length b.pos.val work work' ∧
          ∀ T : Moment, Compat L T.now → Good nodes T b0 → x ≠ c → (T.next i.val ↔ value = true) →
            ∃ w, work'.val = work.val ++ [w] ∧ Good nodes T w ⦄ := by
      split
      · step as ⟨o, ho⟩
        rw [ho]
        have l1 := p1.next
        step with want_spec b0.next i value (by omega) p1.nextCodes as ⟨r2, v, v1, v2, v3⟩
        split
        · step as ⟨w, w1, w2⟩
          exact ⟨Or.inr ⟨_, w1, ⟨p1.pos, p1.now, by simp only []; omega, p1.defer, p1.nowCodes, v2⟩,
            by simp only [p2]⟩, fun T hT hg _ hv => ⟨_, w1, hg.now, (v3 T.next hg.next hv).2, hg.defer⟩⟩
        · simp only [WP.spec_ok]
          exact ⟨Or.inl rfl, fun T hT hg _ hv => absurd (v3 T.next hg.next hv).1 (by assumption)⟩
      · simp only [WP.spec_ok]
        refine ⟨Or.inl rfl, fun T _ _ hne _ => ?_⟩
        exact absurd hne (by simpa using ‹¬ (x != c) = true›)
    step with key as ⟨work', k1, k2⟩
    step with need_spec b0 l value hL p1 hl as ⟨r1, b1, q1, q2, q3, q4⟩
    refine ⟨q1, by rw [q2, p2], k1, fun T hT hg hv hv' => ?_⟩
    have g0 := (p4 T hT hg hv).2
    by_cases h : T.now l.val ↔ value = true
    · exact Or.inl (q4 T hT g0 h)
    · exact Or.inr (k2 T hT g0 (letter_denies hT (l := l.val) (by omega) (by rw [hx]) hc h) (hv'.resolve_left h))
  · simp only [WP.spec_ok, WP.uncurry']
    exact ⟨p1, p2, Or.inl rfl, fun T hT hg hv _ => absurd (p4 T hT hg hv).1 (by assumption)⟩

@[step]
theorem resolve_spec (b : Branch) (work : alloc.vec.Vec Branch) (hN : NodesOk nodes atoms)
    (hL : LetterOk nodes L) (hb : BranchOk nodes.length b) (hp : 0 < b.pos.val)
    (hw : work.length < 4000000000) :
    resolve nodes L b work ⦃ o b' work' => BranchOk nodes.length b' ∧ b'.pos.val = b.pos.val - 1 ∧
      Added nodes.length (b.pos.val - 1) work work' ∧
      ∀ T : Moment, Local nodes T → Compat L T.now → Good nodes T b → Split nodes T o b' work work' ⦄ := by
  have h1 := hb.pos
  have h2 := hL.length
  have h3 := hb.now
  unfold resolve
  step as ⟨i, hi⟩
  have him : i.val < nodes.length := by omega
  step as ⟨wanted, hwd⟩
  have hb' : BranchOk nodes.length { b with pos := i } := ⟨by simp only []; omega, hb.2, hb.3, hb.4, hb.5, hb.6⟩
  have same_ : ∀ T : Moment, Good nodes T b → Good nodes T { b with pos := i } := fun T hg => ⟨hg.1, hg.2, hg.3⟩
  have hwc := hb.nowCodes i.val (by omega)
  have hwd' : wanted.val = dig b.now i.val := by rw [hwd]
  -- the wanted value is the actual one
  have wants : ∀ T : Moment, wanted.val ≠ 0 → Good nodes T b → (T.now i.val ↔ wanted.val = 1) := by
    intro T h0 hg
    have := hg.now i.val (by omega)
    rw [← hwd'] at this hwc
    constructor
    · intro ht; by_contra hne; exact this.2 (by omega) ht
    · exact this.1
  split
  · simp only [WP.spec_ok, WP.uncurry']
    exact ⟨hb', hi, Or.inl rfl, fun T _ _ hg => Or.inl ⟨rfl, same_ T hg⟩⟩
  · have hw0 : wanted.val ≠ 0 := fun h => ‹¬ wanted = 0#u8› (Vec.uv_eq.mpr h)
    step as ⟨x, hx⟩
    have hx' : x.val = dig L i.val := by rw [hx]
    have hxc := hL.codes i.val (by omega)
    split
    · have hx0 : x.val ≠ 0 := by
        have := ‹(x != 0#u8) = true›
        rw [bne_iff_ne] at this
        exact fun h => this (Vec.uv_eq.mpr h)
      simp only [WP.spec_ok, WP.uncurry']
      refine ⟨hb', hi, Or.inl rfl, fun T _ hT hg => Or.inl ⟨?_, same_ T hg⟩⟩
      have t1 := wants T hw0 hg
      have t2 := hT i.val (by omega)
      rw [← hx'] at t2 hxc
      rw [← hwd'] at hwc
      simp only [decide_eq_true_eq, Vec.uv_eq]
      by_contra hne
      rcases (show x.val = 1 ∨ x.val = 2 by omega) with e | e
      · have := t1.mp (t2.1 e); omega
      · have := mt t1.mpr (t2.2 e); omega
    · have hx0 : x.val = 0 := by
        have := ‹¬ (x != 0#u8) = true›
        rw [bne_iff_ne, not_not] at this
        rw [this]; rfl
      have hcov := hL.covers i.val him
      have hnode := hN i.val him
      have hloc : ∀ T : Moment, Local nodes T → LocalAt T i.val nodes.val[i.val]! := fun T h => h i.val him
      step as ⟨nd, hnd⟩
      have hun : ∀ T : Moment, Unmet T i.val nodes.val[i.val]! ↔ Unmet T i.val nd := fun T => by rw [hnd]
      rw [← hnd] at hcov hnode hloc
      have hval : ∀ T : Moment, Good nodes T b → (T.now i.val ↔ (decide (wanted = 1#u8)) = true) := by
        intro T hg; rw [wants T hw0 hg, decide_eq_true_eq, Vec.uv_eq]; exact Iff.rfl
      cases nd with
      | Const c => exact absurd (by rw [← hx']; exact hx0) hcov
      | Atom a => exact absurd (by rw [← hx']; exact hx0) hcov
      | Not a =>
        simp only [NodeOk, LocalAt] at hnode hloc ⊢
        step with need_spec { b with pos := i } a _ hL hb' (by omega) as ⟨o, b1, q1, q2, q3, q4⟩
        refine ⟨q1, by rw [q2]; exact hi, Or.inl rfl, fun T hT1 hT2 hg => Or.inl (q4 T hT2 (same_ T hg) ?_)⟩
        have t1 := hloc T hT1
        have t2 := hval T hg
        rw [t1] at t2
        by_cases e : wanted = 1#u8 <;> simp only [e, decide_true, decide_false, not_true_eq_false,
          not_false_eq_true, Bool.false_eq_true, iff_true, iff_false, not_not] at t2 ⊢ <;> exact t2
      | And l r =>
        simp only [NodeOk, LocalAt] at hnode hloc ⊢
        split
        · rename_i e
          step with both_spec { b with pos := i } l r true hL hb' (by omega) (by omega) as ⟨o, b1, q1, q2, q3⟩
          refine ⟨q1, by rw [q2]; exact hi, Or.inl rfl, fun T hT1 hT2 hg => Or.inl ?_⟩
          have t := (hloc T hT1).mp ((hval T hg).mpr (by simpa using e))
          exact q3 T hT2 (same_ T hg) (by simpa using t.1) (by simpa using t.2)
        · rename_i e
          step with either_spec { b with pos := i } l r false work hL hb' (by omega) (by omega) hw
            as ⟨o, b1, w1, q1, q2, q3, q4⟩
          refine ⟨q1, by rw [q2]; exact hi, by rw [← hi]; exact q3, fun T hT1 hT2 hg => ?_⟩
          have t := mt (hloc T hT1).mpr (mt (hval T hg).mp (by simpa using e))
          refine q4 T hT2 (same_ T hg) ?_
          simp only [Bool.false_eq_true, iff_false]; tauto
      | Or l r =>
        simp only [NodeOk, LocalAt] at hnode hloc ⊢
        split
        · rename_i e
          step with either_spec { b with pos := i } l r true work hL hb' (by omega) (by omega) hw
            as ⟨o, b1, w1, q1, q2, q3, q4⟩
          refine ⟨q1, by rw [q2]; exact hi, by rw [← hi]; exact q3, fun T hT1 hT2 hg => ?_⟩
          have t := (hloc T hT1).mp ((hval T hg).mpr (by simpa using e))
          exact q4 T hT2 (same_ T hg) (by simpa using t)
        · rename_i e
          step with both_spec { b with pos := i } l r false hL hb' (by omega) (by omega) as ⟨o, b1, q1, q2, q3⟩
          refine ⟨q1, by rw [q2]; exact hi, Or.inl rfl, fun T hT1 hT2 hg => Or.inl ?_⟩
          have t := mt (hloc T hT1).mpr (mt (hval T hg).mp (by simpa using e))
          push Not at t
          exact q3 T hT2 (same_ T hg) (by simpa using t.1) (by simpa using t.2)
      | Next a =>
        simp only [NodeOk, LocalAt] at hnode hloc ⊢
        have l1 := hb.next
        step with want_spec b.next a _ (by omega) hb.nextCodes as ⟨o, v, v1, v2, v3⟩
        refine ⟨⟨by simp only []; omega, hb.2, by simp only []; omega, hb.4, hb.5, v2⟩, hi, Or.inl rfl,
          fun T hT1 hT2 hg => Or.inl ?_⟩
        obtain ⟨g1, g2⟩ := v3 T.next hg.next (by rw [← hloc T hT1]; exact hval T hg)
        exact ⟨g1, hg.now, g2, hg.defer⟩
      | Until l r =>
        simp only [NodeOk, LocalAt] at hnode hloc ⊢
        split
        · rename_i e
          step with until_spec { b with pos := i } i l r true work hL hb' him (by omega) (by omega) hw
            as ⟨o, b1, w1, q1, q2, q3, q4⟩
          refine ⟨q1, by rw [q2]; exact hi, by rw [← hi]; exact q3, fun T hT1 hT2 hg => ?_⟩
          have t0 := (hval T hg).mpr (by simpa using e)
          have t := (hloc T hT1).mp t0
          refine q4 T hT2 (same_ T hg) ?_
          rw [hun]; simp only [Unmet, iff_true]; tauto
        · rename_i e
          step with release_spec { b with pos := i } i l r false work hL hb' him (by omega) (by omega) hw
            as ⟨o, b1, w1, q1, q2, q3, q4⟩
          refine ⟨q1, by rw [q2]; exact hi, by rw [← hi]; exact q3, fun T hT1 hT2 hg => ?_⟩
          have t := mt (hloc T hT1).mpr (mt (hval T hg).mp (by simpa using e))
          push Not at t
          refine q4 T hT2 (same_ T hg) (by simpa using t.1) ?_
          simp only [Bool.false_eq_true, iff_false]; tauto
      | Release l r =>
        simp only [NodeOk, LocalAt] at hnode hloc ⊢
        split
        · rename_i e
          step with release_spec { b with pos := i } i l r true work hL hb' him (by omega) (by omega) hw
            as ⟨o, b1, w1, q1, q2, q3, q4⟩
          refine ⟨q1, by rw [q2]; exact hi, by rw [← hi]; exact q3, fun T hT1 hT2 hg => ?_⟩
          have t := (hloc T hT1).mp ((hval T hg).mpr (by simpa using e))
          exact q4 T hT2 (same_ T hg) (by simpa using t.1) (by simpa using t.2)
        · rename_i e
          step with until_spec { b with pos := i } i l r false work hL hb' him (by omega) (by omega) hw
            as ⟨o, b1, w1, q1, q2, q3, q4⟩
          refine ⟨q1, by rw [q2]; exact hi, by rw [← hi]; exact q3, fun T hT1 hT2 hg => ?_⟩
          have t0 := mt (hval T hg).mp (by simpa using e)
          have t := mt (hloc T hT1).mpr t0
          refine q4 T hT2 (same_ T hg) ?_
          rw [hun]; simp only [Unmet, Bool.false_eq_true, iff_false]; tauto

end
end kernel.kernel
