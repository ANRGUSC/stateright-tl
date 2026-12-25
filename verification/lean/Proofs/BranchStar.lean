import Proofs.Main

/-!
# Fair CTL* by reduction to singleton and batched LTL

The path language includes state observations and quantified subpaths. State
formulas are the Boolean closure of observations and existential path queries.
This matches the two evaluation contexts in temporal/ctl_star.rs. Universal
quantification is the dual of existential quantification.

The bridge below uses the translated Rust refutation kernel. It needs
correspondence of each actual query's tables, including its selected roots and
negated path formula. No completeness assumption on the kernel is needed:
the result applies only when every query used in the reduction is conclusive.
The Rust adapter, caching and the separate optimized product search are outside
this proof.
-/

namespace BranchStar
open Spec

def rooted (G : TS) (s : ℕ) : TS := { G with initial := fun t => t = s }

def FairFrom (G : TS) (F : List Fairness) (s : ℕ) (ρ : ℕ → Step) : Prop :=
  Run (rooted G s) ρ ∧ ∀ c ∈ F, Fair c ρ

def ExistsPath (G : TS) (F : List Fairness) (φ : LTL) (s : ℕ) : Prop :=
  ∃ ρ, FairFrom G F s ρ ∧ Holds ρ φ 0

section
open Aeneas Aeneas.Std Result kernel.kernel

/-- A receipt for a single conclusive label. Empty fair languages give
false via refute, which has no feasibility precondition. -/
def KernelBit (G : TS) (F : List Fairness) (φ : LTL) (s : ℕ) (b : Bool) : Prop :=
  ∃ (P : Type) (inst : Poll P) (g : Graph) (fair : alloc.vec.Vec Class)
      (f : Formula) (lim : Limits) (p p' : P),
    Answers inst ∧ RepresentsGraph g (rooted G s) ∧ RepresentsFairness g fair F ∧
    Denotes g f f.root.val (.not φ) ∧
    ((b = false ∧ refute inst g fair f lim p = Result.ok (Outcome.Verified, p')) ∨
     (b = true ∧ ∃ t, refute inst g fair f lim p = Result.ok (Outcome.Violated t, p')))

theorem kernel_bit_iff {G : TS} {F : List Fairness} {φ : LTL} {s : ℕ} {b : Bool}
    (h : KernelBit G F φ s b) : b = true ↔ ExistsPath G F φ s := by
  obtain ⟨P, inst, g, fair, f, lim, p, p', ans, rg, rf, d, out⟩ := h
  rcases out with ⟨rfl, ok⟩ | ⟨rfl, t, ok⟩
  · constructor
    · intro he
      cases he
    · rintro ⟨ρ, ⟨run, hf⟩, hp⟩
      have hn := refute_verified_sound ans ok rg rf d ρ run hf
      rw [Holds] at hn
      exact False.elim (hn hp)
  · obtain ⟨_, run, hf, hp⟩ := refute_violated_genuine ans ok rg rf d
    rw [Holds] at hp
    exact ⟨fun _ => ⟨_, ⟨run, hf⟩, Classical.byContradiction hp⟩, fun _ => rfl⟩
/-- A genuine lasso has its recorded start as the first source even when
the prefix is empty. -/
theorem first_source {G : TS} {s : ℕ} {pre cycle : List Step}
    (h : ValidLasso G s pre cycle) : (unroll pre cycle 0).1 = s := by
  obtain ⟨_, ne, entry, hp, hc⟩ := h
  cases pre with
  | cons x xs =>
    rcases x with ⟨u, k⟩
    simp [Leads] at hp
    simpa [unroll, List.getElem!_eq_getElem?_getD] using hp.1
  | nil =>
    cases cycle with
    | nil => exact False.elim (ne rfl)
    | cons x xs =>
      rcases x with ⟨u, k⟩
      simp [Leads] at hp hc
      simpa [unroll, List.getElem!_eq_getElem?_getD] using hc.1.trans hp.symm

/-- One call using all unresolved roots. A verified refutation assigns
false to all of them. A violation assigns true to its start only. -/
def BatchReply (G : TS) (F : List Fairness) (φ : LTL) (R : ℕ → Prop) (a : Option ℕ) : Prop :=
  ∃ (P : Type) (inst : Poll P) (g : Graph) (fair : alloc.vec.Vec Class)
      (f : Formula) (lim : Limits) (p p' : P),
    Answers inst ∧ RepresentsGraph g {G with initial := R} ∧ RepresentsFairness g fair F ∧
    Denotes g f f.root.val (.not φ) ∧
    ((a = none ∧ refute inst g fair f lim p = Result.ok (Outcome.Verified, p')) ∨
     (∃ t, a = some t.start.val ∧
       refute inst g fair f lim p = Result.ok (Outcome.Violated t, p')))

theorem batch_reply_sound {G : TS} {F : List Fairness} {φ : LTL} {R : ℕ → Prop} {a : Option ℕ}
    (h : BatchReply G F φ R a) :
    match a with
    | none => ∀ s, R s → ¬ ExistsPath G F φ s
    | some s => R s ∧ ExistsPath G F φ s := by
  obtain ⟨P, inst, g, fair, f, lim, p, p', ans, rg, rf, d, out⟩ := h
  rcases out with ⟨rfl, ok⟩ | ⟨t, rfl, ok⟩
  · rintro s hs ⟨ρ, ⟨run, hf⟩, hp⟩
    have he : (ρ 0).1 = s := run.1
    have hm : R (ρ 0).1 := he.symm ▸ hs
    have hn := refute_verified_sound ans ok rg rf d ρ ⟨hm, run.2⟩ hf
    rw [Holds] at hn
    exact hn hp
  · obtain ⟨hl, run, hf, hp⟩ := refute_violated_genuine ans ok rg rf d
    rw [Holds] at hp
    exact ⟨hl.initial, _, ⟨⟨first_source hl, run.2⟩, hf⟩, Classical.byContradiction hp⟩

/-- A positive bit can instead be justified by replaying a supplied trace.
Replay expects already validated inputs, unlike the search entry point. -/
def RecordedPositive (G : TS) (F : List Fairness) (φ : LTL) (R : ℕ → Prop) (s : ℕ) : Prop :=
  ∃ (g : Graph) (fair : alloc.vec.Vec Class) (f : Formula) (t : Trace),
    GraphOk g ∧ ClassesOk fair (states g) g.dst.length ∧ FormulaOk f g.dst.length ∧
    RepresentsGraph g {G with initial := R} ∧ RepresentsFairness g fair F ∧
    Denotes g f f.root.val (.not φ) ∧ t.start.val = s ∧ refutes g fair f t = Result.ok true

theorem recorded_positive_sound {G : TS} {F : List Fairness} {φ : LTL}
    {R : ℕ → Prop} {s : ℕ} (h : RecordedPositive G F φ R s) :
    R s ∧ ExistsPath G F φ s := by
  obtain ⟨g, fair, f, t, hg, hc, hf, rg, rf, d, rfl, ok⟩ := h
  have spec := refutes_spec g fair f t hg hc hf
  rw [ok] at spec
  simp only [WP.spec_ok] at spec
  obtain ⟨hl, hfair, hbad⟩ := spec.1 (by trivial)
  have valid := lasso_of hg rg hl
  have run := (runOf_iff hg rg _).mp hl.run
  have hs := fun i => (hl.run.2 i).1
  have hp : ¬ Holds (runOf t) (.not φ) 0 := fun hh => hbad ((satisfies_iff hf d hs).mpr hh)
  rw [Holds] at hp
  exact ⟨valid.initial, runOf t, ⟨⟨first_source valid, run.2⟩, (fairRun_iff rf hs).mp hfair⟩,
    Classical.byContradiction hp⟩

/-- A finite transcript, indexed by its remaining roots. No call is
needed if the last positive answer exhausted the set. -/
inductive Batch (G : TS) (F : List Fairness) (φ : LTL) (labels : ℕ → Bool) :
    (ℕ → Prop) → Prop where
  | empty {R : ℕ → Prop} (done : ∀ s, ¬ R s) : Batch G F φ labels R
  | finish {R : ℕ → Prop} (last : BatchReply G F φ R none)
      (zero : ∀ s, R s → labels s = false) : Batch G F φ labels R
  | step {R : ℕ → Prop} {s : ℕ}
      (hit : BatchReply G F φ R (some s) ∨ RecordedPositive G F φ R s)
      (one : labels s = true)
      (rest : Batch G F φ labels (fun t => R t ∧ t ≠ s)) : Batch G F φ labels R

theorem batch_correct {G : TS} {F : List Fairness} {φ : LTL}
    {labels : ℕ → Bool} {R : ℕ → Prop} (h : Batch G F φ labels R) :
    ∀ s, R s → (labels s = true ↔ ExistsPath G F φ s) := by
  induction h with
  | empty done =>
    intro s hs
    exact False.elim (done s hs)
  | finish last zero =>
    intro s hs
    have hn := batch_reply_sound last s hs
    simp [zero s hs, hn]
  | @step R s hit one rest ih =>
    intro t ht
    by_cases he : t = s
    · subst t
      have hpos : R s ∧ ExistsPath G F φ s := by
        rcases hit with search | replay
        · exact batch_reply_sound search
        · exact recorded_positive_sound replay
      exact ⟨fun _ => hpos.2, fun _ => one⟩
    · exact ih t ⟨ht, he⟩

end

/-- Only require a label for actual vertices of the completed graph. -/
structure Domain (G : TS) where
  member : ℕ → Prop
  roots : ∀ s, G.initial s → member s
  closed : ∀ s k, member s → k < G.deg s → member (G.target s k)

variable {G : TS} {F : List Fairness}

theorem stays {s : ℕ} {ρ : ℕ → Step} (D : Domain G) (hs : D.member s)
    (h : FairFrom G F s ρ) : ∀ i, D.member (ρ i).1 := by
  intro i
  induction i with
  | zero =>
    have he : (ρ 0).1 = s := h.1.1
    exact he.symm ▸ hs
  | succ i ih =>
    have he : (ρ (i+1)).1 = G.target (ρ i).1 (ρ i).2 := (h.1.2 i).2
    rw [he]
    exact D.closed _ _ ih (h.1.2 i).1

inductive Path where
  | atom (p : ℕ → Bool)
  | neg (a : Path)
  | conj (a b : Path)
  | disj (a b : Path)
  | next (a : Path)
  | until (a b : Path)
  | release (a b : Path)
  | ex (a : Path)

inductive State where
  | atom (p : ℕ → Bool)
  | neg (a : State)
  | conj (a b : State)
  | disj (a b : State)
  | ex (a : Path)

/-- A fresh fair run starts at the current source for each nested quantifier.
Temporal operators retain the *same* run. -/
def meaning (G : TS) (F : List Fairness) : Path → (ℕ → Step) → ℕ → Prop
  | .atom p, ρ, i => p (ρ i).1 = true
  | .neg a, ρ, i => ¬ meaning G F a ρ i
  | .conj a b, ρ, i => meaning G F a ρ i ∧ meaning G F b ρ i
  | .disj a b, ρ, i => meaning G F a ρ i ∨ meaning G F b ρ i
  | .next a, ρ, i => meaning G F a ρ (i + 1)
  | .until a b, ρ, i =>
    ∃ j, i ≤ j ∧ meaning G F b ρ j ∧ ∀ k, i ≤ k → k < j → meaning G F a ρ k
  | .release a b, ρ, i =>
    ∀ j, i ≤ j → meaning G F b ρ j ∨ ∃ k, i ≤ k ∧ k < j ∧ meaning G F a ρ k
  | .ex a, ρ, i => ∃ σ, FairFrom G F (ρ i).1 σ ∧ meaning G F a σ 0

def satisfies (G : TS) (F : List Fairness) : State → ℕ → Prop
  | .atom p, s => p s = true
  | .neg a, s => ¬ satisfies G F a s
  | .conj a b, s => satisfies G F a s ∧ satisfies G F b s
  | .disj a b, s => satisfies G F a s ∨ satisfies G F b s
  | .ex a, s => ∃ ρ, FairFrom G F s ρ ∧ meaning G F a ρ 0

theorem universal (a : Path) (s : ℕ) :
    satisfies G F (.neg (.ex (.neg a))) s ↔
      ∀ ρ, FairFrom G F s ρ → meaning G F a ρ 0 := by
  simp [satisfies, meaning]

abbrev Oracle := LTL → ℕ → Bool

def flatten (o : Oracle) : Path → LTL
  | .atom p => .atom (fun x => p x.1 = true)
  | .neg a => .not (flatten o a)
  | .conj a b => .and (flatten o a) (flatten o b)
  | .disj a b => .or (flatten o a) (flatten o b)
  | .next a => .next (flatten o a)
  | .until a b => .until (flatten o a) (flatten o b)
  | .release a b => .release (flatten o a) (flatten o b)
  | .ex a => .atom (fun x => o (flatten o a) x.1 = true)

def label (o : Oracle) : State → ℕ → Bool
  | .atom p, s => p s
  | .neg a, s => !(label o a s)
  | .conj a b, s => label o a s && label o b s
  | .disj a b, s => label o a s || label o b s
  | .ex a, s => o (flatten o a) s

/-- Local obligations for a table. Only the subqueries actually used in
this formula are required, with a bit for each vertex. -/
def Table (D : Domain G) (F : List Fairness) (o : Oracle) (φ : LTL) : Prop :=
  (∀ s, D.member s → KernelBit G F φ s (o φ s)) ∨ Batch G F φ (o φ) D.member

theorem table_iff {D : Domain G} {o : Oracle} {φ : LTL} (h : Table D F o φ)
    (s : ℕ) (hs : D.member s) : o φ s = true ↔ ExistsPath G F φ s := by
  rcases h with single | batch
  · exact kernel_bit_iff (single s hs)
  · exact batch_correct batch s hs

def Ready (D : Domain G) (F : List Fairness) (o : Oracle) : Path → Prop
  | .atom _ => True
  | .neg a | .next a => Ready D F o a
  | .conj a b | .disj a b | .until a b | .release a b => Ready D F o a ∧ Ready D F o b
  | .ex a => Ready D F o a ∧ Table D F o (flatten o a)

def Checked (D : Domain G) (F : List Fairness) (o : Oracle) : State → Prop
  | .atom _ => True
  | .neg a => Checked D F o a
  | .conj a b | .disj a b => Checked D F o a ∧ Checked D F o b
  | .ex a => Ready D F o (.ex a)

variable {D : Domain G} {o : Oracle}

theorem flatten_correct {a : Path} (h : Ready D F o a) :
    ∀ ρ : ℕ → Step, (∀ j, D.member (ρ j).1) → ∀ i, Holds ρ (flatten o a) i ↔ meaning G F a ρ i := by
  induction a with
  | atom p => intros; simp only [flatten, Holds, meaning]
  | neg a ih | next a ih =>
    intro ρ hm i
    simp only [flatten, Holds, meaning, ih h ρ hm]
  | conj a b ia ib | disj a b ia ib | «until» a b ia ib | release a b ia ib =>
    intro ρ hm i
    simp only [flatten, Holds, meaning, ia h.1 ρ hm, ib h.2 ρ hm]
  | ex a ih =>
    intro ρ hm i
    rw [flatten, Holds, meaning, table_iff h.2 _ (hm i)]
    constructor
    · rintro ⟨σ, hf, hp⟩
      exact ⟨σ, hf, (ih h.1 σ (stays D (hm i) hf) 0).mp hp⟩
    · rintro ⟨σ, hf, hp⟩
      exact ⟨σ, hf, (ih h.1 σ (stays D (hm i) hf) 0).mpr hp⟩

/-- Pointwise correctness at *every* vertex, including those without fair paths. -/
theorem label_correct {a : State} (h : Checked D F o a) (s : ℕ) (hs : D.member s) :
    label o a s = true ↔ satisfies G F a s := by
  induction a with
  | atom p => simp only [label, satisfies]
  | neg a ih =>
    rw [label, satisfies, ← ih h]
    cases label o a s <;> simp
  | conj a b ia ib | disj a b ia ib =>
    simp [label, satisfies, ia h.1, ib h.2]
  | ex a =>
    rw [label, satisfies, table_iff h.2 s hs]
    constructor
    · rintro ⟨ρ, hf, hp⟩
      exact ⟨ρ, hf, (flatten_correct h.1 ρ (stays D hs hf) 0).mp hp⟩
    · rintro ⟨ρ, hf, hp⟩
      exact ⟨ρ, hf, (flatten_correct h.1 ρ (stays D hs hf) 0).mpr hp⟩

/-- On a completed graph, repeatedly taking the first edge witnesses
feasibility when no fairness classes were supplied. -/
theorem completed_run (s : ℕ) (hs : D.member s)
    (total : ∀ u, D.member u → 0 < G.deg u) : ∃ ρ, FairFrom G [] s ρ := by
  let walk : ℕ → ℕ := Nat.rec s (fun _ t => G.target t 0)
  have hm : ∀ i, D.member (walk i) := by
    intro i
    induction i with
    | zero => exact hs
    | succ i ih => exact D.closed _ 0 ih (total _ ih)
  refine ⟨fun i => (walk i, 0), ⟨rfl, fun i => ⟨total _ (hm i), rfl⟩⟩, ?_⟩
  simp

/-- The explicit feasibility check can be skipped only with a justification
for the all-true labels used on that branch. -/
def Feasibility (D : Domain G) (F : List Fairness) (o : Oracle) : Prop :=
  Table D F o (.const true) ∨
    (F = [] ∧ (∀ u, D.member u → 0 < G.deg u) ∧ ∀ u, D.member u → o (.const true) u = true)

theorem feasible_iff (feas : Feasibility D F o) (s : ℕ) (hs : G.initial s) :
    o (.const true) s = true ↔ ∃ ρ, FairFrom G F s ρ := by
  rcases feas with query | ⟨rfl, total, ok⟩
  · rw [table_iff query s (D.roots s hs)]
    simp [ExistsPath, Holds]
  · exact ⟨fun _ => completed_run s (D.roots s hs) total, fun _ => ok s (D.roots s hs)⟩

/-- All initial states must be feasible to verify. A feasible failing root
takes priority over a different root without a fair continuation. -/
theorem initial_results {a : State} (h : Checked D F o a)
    (feas : Feasibility D F o) :
    ((∀ s, G.initial s → o (.const true) s = true ∧ label o a s = true) ↔
      ∀ s, G.initial s → (∃ ρ, FairFrom G F s ρ) ∧ satisfies G F a s) ∧
    ((∃ s, G.initial s ∧ o (.const true) s = true ∧ label o a s ≠ true) ↔
      ∃ s, G.initial s ∧ (∃ ρ, FairFrom G F s ρ) ∧ ¬ satisfies G F a s) := by
  have hf := feasible_iff feas
  constructor
  · constructor <;> intro hall s hs
    · exact ⟨(hf s hs).mp (hall s hs).1, (label_correct h s (D.roots s hs)).mp (hall s hs).2⟩
    · exact ⟨(hf s hs).mpr (hall s hs).1, (label_correct h s (D.roots s hs)).mpr (hall s hs).2⟩
  · constructor <;> rintro ⟨s, hs, good, bad⟩
    · exact ⟨s, hs, (hf s hs).mp good, fun hp => bad ((label_correct h s (D.roots s hs)).mpr hp)⟩
    · exact ⟨s, hs, (hf s hs).mpr good, fun hp => bad ((label_correct h s (D.roots s hs)).mp hp)⟩

/-- The remaining fair-check outcome requires a missing initial continuation
and no feasible initial violation. -/
theorem no_fair_behavior_iff {a : State} (h : Checked D F o a)
    (feas : Feasibility D F o) :
    ((∃ s, G.initial s ∧ o (.const true) s ≠ true) ∧
      ¬ ∃ s, G.initial s ∧ o (.const true) s = true ∧ label o a s ≠ true) ↔
    ((∃ s, G.initial s ∧ ¬ ∃ ρ, FairFrom G F s ρ) ∧
      ¬ ∃ s, G.initial s ∧ (∃ ρ, FairFrom G F s ρ) ∧ ¬ satisfies G F a s) := by
  rw [(initial_results h feas).2]
  apply and_congr_left
  intro _
  constructor <;> rintro ⟨s, hs, hn⟩
  · exact ⟨s, hs, fun hp => hn ((feasible_iff feas s hs).mpr hp)⟩
  · exact ⟨s, hs, fun hp => hn ((feasible_iff feas s hs).mp hp)⟩

end BranchStar
