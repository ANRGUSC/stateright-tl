-- Truth-vector construction for proving universal LTL over a supplied label table.
namespace Certificate.Temporal
open Streett

inductive F where
  | const : Bool → F
  | atom : Nat → F
  | neg : F → F
  | both : F → F → F
  | next : F → F
  | until : F → F → F
deriving DecidableEq, Repr

structure Step where
  to : Nat
  atoms : List Nat
  label : Mark

structure Board where
  roots : List Nat
  count : Nat
  out : Nat → List Step

def Holds (w : Nat → Step) (i : Nat) : F → Prop
  | .const b => b = true
  | .atom j => j ∈ (w i).atoms
  | .neg a => ¬ Holds w i a
  | .both a b => Holds w i a ∧ Holds w i b
  | .next a => Holds w (i+1) a
  | .until a b => ∃ j, i ≤ j ∧ Holds w j b ∧ ∀ k, i ≤ k → k < j → Holds w k a

theorem unfoldU (w i a b) : Holds w i (.until a b) ↔
    Holds w i b ∨ (Holds w i a ∧ Holds w (i+1) (.until a b)) := by
  simp only [Holds]
  constructor
  · rintro ⟨j,hj,hb,ha⟩
    by_cases h : i = j
    · exact Or.inl (h.symm ▸ hb)
    · exact Or.inr ⟨ha i (by omega) (by omega),j,by omega,hb,fun k hk => ha k (by omega)⟩
  · rintro (h|⟨ha,j,hj,hb,wait⟩)
    · exact ⟨i,by omega,h,by intros; omega⟩
    · refine ⟨j,by omega,hb,?_⟩
      intro k hk lt
      by_cases eq : k = i
      · exact eq.symm ▸ ha
      · exact wait k (by omega) lt

def read (f : F) : List F → List Bool → Bool
  | a::rest, b::bs => if a = f then b else read f rest bs
  | _,_ => false

theorem readMap {f : F} {fs : List F} (h : f ∈ fs) (v : F → Bool) :
    read f fs (fs.map v) = v f := by
  induction fs with
  | nil => simp at h
  | cons a rest ih =>
    by_cases e : a = f
    · simp [read,e]
    · simp only [List.map_cons, read, if_neg e]
      exact ih ((List.mem_cons.mp h).resolve_left (Ne.symm e))

def covers (fs : List F) : F → Bool
  | .const _ | .atom _ => true
  | .neg a => covers fs a
  | .both a b => covers fs a && covers fs b
  | .next a => fs.contains a
  | .until a b => fs.contains (.until a b) && covers fs a && covers fs b

def delta (fs : List F) (e : Step) (future : List Bool) : F → Bool
  | .const b => b
  | .atom j => e.atoms.contains j
  | .neg a => !delta fs e future a
  | .both a b => delta fs e future a && delta fs e future b
  | .next a => read a fs future
  | .until a b => delta fs e future b || (delta fs e future a && read (.until a b) fs future)

open Classical in
noncomputable def truth (w : Nat → Step) (i : Nat) (f : F) := decide (Holds w i f)
@[simp] theorem truth_iff (w i f) : truth w i f = true ↔ Holds w i f := by
  simp [truth]

theorem correct {fs : List F} {f : F} (ok : covers fs f) (w i) :
    delta fs (w i) (fs.map (truth w (i+1))) f = truth w i f := by
  induction f with
  | const b => simp [delta,truth,Holds]
  | atom j => apply Bool.eq_iff_iff.mpr; simp [delta,Holds]
  | neg a ih =>
    apply Bool.eq_iff_iff.mpr
    simp only [covers] at ok
    simp [delta,ih ok,Holds,truth]
  | both a b ha hb =>
    simp [covers] at ok
    apply Bool.eq_iff_iff.mpr
    simp [delta,ha ok.1,hb ok.2,Holds]
  | next a ih =>
    simp [covers] at ok
    apply Bool.eq_iff_iff.mpr
    simp [delta,readMap ok,Holds]
  | «until» a b ha hb =>
    simp only [covers,Bool.and_eq_true,List.contains_iff_mem] at ok
    apply Bool.eq_iff_iff.mpr
    simp only [delta,ha ok.1.2,hb ok.2,readMap ok.1.1,Bool.or_eq_true,Bool.and_eq_true,truth_iff]
    exact (unfoldU w i a b).symm


def fulfilled (fs : List F) (e : Step) (nextBits : List Bool) : F → Bool
  | .until a b => !delta fs e nextBits (.until a b) || delta fs e nextBits b
  | _ => true

-- A true until cannot be postponed forever, by its denotational meaning.
theorem fulfills {fs : List F} (w : Nat → Step) (f : F) (ok : covers fs f) :
    Inf (fun i => fulfilled fs (w i) (fs.map (truth w (i+1))) f) := by
  intro i
  cases f with
  | «until» a b =>
    have hb : covers fs b := by simp only [covers,Bool.and_eq_true] at ok; exact ok.2
    by_cases h : Holds w i (.until a b)
    · rw [Holds] at h
      obtain ⟨j,hj,hb',_⟩ := h
      exact ⟨j,hj,by simp only [fulfilled,correct hb, Bool.or_eq_true]; exact Or.inr ((truth_iff ..).mpr hb')⟩
    · refine ⟨i,Nat.le_refl _,?_⟩
      simp [fulfilled,correct ok,truth,h]
  | _ => exact ⟨i,Nat.le_refl _,rfl⟩

def vectors : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (vectors n).map (false :: ·) ++ (vectors n).map (true :: ·)

theorem complete (fs : List F) (v : F → Bool) : fs.map v ∈ vectors fs.length := by
  induction fs with
  | nil => simp [vectors]
  | cons a rest ih =>
    cases e : v a <;> simp [vectors,e,ih]

def extend (b : Board) (fs : List F) (e : Step) (bits : List Bool) : Mark :=
  let extra := List.range fs.length
  let hit := fun j => fulfilled fs e bits (fs[j]?.getD (.const true))
  ⟨e.label.req ++ extra.map (b.count + ·),
   e.label.resp ++ (extra.filter hit).map (b.count + ·)⟩

def product (b : Board) (fs : List F) : Graph where
  count := b.count + fs.length
  out := fun v => (b.out v.1).flatMap fun e =>
    (vectors fs.length).filterMap fun bits =>
      if fs.map (delta fs e bits) = v.2 then some ((e.to,bits),extend b fs e bits) else none

def roots (b : Board) (fs : List F) (goal : F) (d : List V) :=
  b.roots.all fun s => (vectors fs.length).all fun bits =>
    read goal fs bits || d.contains (s,bits)

def Run (b : Board) (s : Nat → Nat) (w : Nat → Step) :=
  s 0 ∈ b.roots ∧ ∀ i, w i ∈ b.out (s i) ∧ (w i).to = s (i+1)

noncomputable def marked (b : Board) (fs : List F) (w : Nat → Step) (i : Nat) :=
  extend b fs (w i) (fs.map (truth w (i+1)))

theorem preserved {b : Board} {fs : List F} (ready : ∀ f ∈ fs, covers fs f)
    (w : Nat → Step) (h : Fair b.count (fun i => (w i).label)) :
    Fair (product b fs).count (marked b fs w) := by
  intro c hc req
  change c < b.count + fs.length at hc
  by_cases base : c < b.count
  · have often : Inf (fun i => c ∈ (w i).label.req) := by
      intro i
      obtain ⟨j,hj,r⟩ := req i
      refine ⟨j,hj,?_⟩
      simp [marked,extend] at r
      rcases r with valid|⟨k,_,hk⟩
      · exact valid
      · omega
    intro i
    obtain ⟨j,hj,r⟩ := h c base often i
    exact ⟨j,hj,List.mem_append_left _ r⟩
  · let k := c - b.count
    have hk : k < fs.length := by unfold k; omega
    intro i
    obtain ⟨j,hj,hit⟩ := fulfills w fs[k] (ready _ (List.getElem_mem hk)) i
    refine ⟨j,hj,List.mem_append_right _ ?_⟩
    apply List.mem_map.mpr
    refine ⟨k,List.mem_filter.mpr ⟨List.mem_range.mpr hk,?_⟩,by unfold k; omega⟩
    simpa [List.getElem?_eq_getElem hk] using hit

theorem universal {b : Board} {fs : List F} {goal : F} {d : List V} {rs : List Round}
    (head : goal ∈ fs) (ok : fs.all (covers fs))
    (init : roots b fs goal d) (cl : closed (product b fs) d)
    (cert : reject (product b fs) d rs)
    (s : Nat → Nat) (w : Nat → Step) (run : Run b s w)
    (fair : Fair b.count (fun i => (w i).label)) : Holds w 0 goal := by
  apply Classical.byContradiction
  intro bad
  let x : Nat → V := fun i => (s i,fs.map (truth w i))
  have start : x 0 ∈ d := by
    unfold roots at init
    have h := List.all_eq_true.mp (List.all_eq_true.mp init _ run.1) _ (complete fs (truth w 0))
    rw [readMap head] at h
    simpa [x,truth,bad] using h
  have ready := List.all_eq_true.mp ok
  have path : Path (product b fs) x (marked b fs w) := by
    intro i
    apply List.mem_flatMap.mpr
    refine ⟨w i,(run.2 i).1, List.mem_filterMap.mpr ?_⟩
    refine ⟨_,complete fs (truth w (i+1)),?_⟩
    have same : fs.map (delta fs (w i) (fs.map (truth w (i+1)))) = fs.map (truth w i) :=
      List.map_congr_left (fun f hf => correct (ready f hf) w i)
    simp [x,same,(run.2 i).2,marked]
  exact noFair cl cert x _ start path (preserved ready w fair)

end Certificate.Temporal
