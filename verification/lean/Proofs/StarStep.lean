import Proofs.Roots
import Proofs.SharedStar

/-!
# Fair CTL* batch decisions in the Rust source

Rust calls the translated step with a graph restricted to the unresolved
roots and the negation of a flattened path query. Each successful reply
refines a BranchStar batch action. The driver below uses a list of roots
in storage order and a label map. Its two removal rules describe the final
slot and interior slot cases of Vec::swap_remove.

The translated loop refines this model under local callback contracts.
The host supplies the represented tables, performs the list and label
operations, and only publishes labels on success. Table building, storage,
predicate evaluation and formula caching are outside this source proof.
-/
namespace BranchStar.Rust
open Spec Aeneas Aeneas.Std Result kernel.kernel kernel.star_step

section
variable {P : Type} {inst : Poll P} {g : Graph} {fair : alloc.vec.Vec Class}
    {f : Formula} {lim : Limits} {p q : P}

def classify (residual : Bool) : Outcome → Reply
  | .Verified => .Finish
  | .Violated t => if residual then .MissingWitness else .Found t
  | .Stopped => .Stopped
  | _ => .Internal

/-- Exact response contract, including cancellation, a bad replay, and an
omitted witness in the supplied evidence. -/
def Decision (inst : Poll P) (g : Graph) (fair : alloc.vec.Vec Class) (f : Formula)
    (lim : Limits) (p : P) (req : Request) (r : Reply) (q : P) : Prop :=
  match req with
  | .Replay t => ∃ b, refutes g fair f t = Result.ok b ∧ q = p ∧
      r = (if b then Reply.Found t else Reply.BadWitness)
  | .Search => ∃ o, refute inst g fair f lim p = Result.ok (o, q) ∧ r = classify false o
  | .Residual => ∃ o, refute inst g fair f lim p = Result.ok (o, q) ∧ r = classify true o

theorem step_exact (ans : Answers inst) (hg : GraphOk g)
    (hc : ClassesOk fair (states g) g.dst.length) (hf : FormulaOk f g.dst.length)
    (lim : Limits) (p : P) (req : Request) :
    ∃ r q, kernel.star_step.step inst g fair f lim p req = Result.ok (r,q) ∧
      Decision inst g fair f lim p req r q := by
  cases req with
  | Replay t =>
    obtain ⟨b, h, _⟩ := spec_ok_exists (refutes_spec g fair f t hg hc hf)
    refine ⟨if b then Reply.Found t else Reply.BadWitness, p, ?_, b, h, rfl, rfl⟩
    unfold kernel.star_step.step
    simp only [h, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
    cases b <;> rfl
  | Search =>
    obtain ⟨⟨o,q⟩, h, _⟩ := spec_ok_exists (refute_spec ans g fair f lim p)
    refine ⟨classify false o, q, ?_, o, h, rfl⟩
    unfold kernel.star_step.step
    simp only [h, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
    cases o <;> rfl
  | Residual =>
    obtain ⟨⟨o,q⟩, h, _⟩ := spec_ok_exists (refute_spec ans g fair f lim p)
    refine ⟨classify true o, q, ?_, o, h, rfl⟩
    unfold kernel.star_step.step
    simp only [h, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair]
    cases o <;> rfl

variable {G : TS} {F : List Fairness} {φ : LTL} {R : ℕ → Prop}

/-- When the remaining evidence proves incomplete, the error is backed
by an actual violating trace. No error is turned into a negative bit. -/
def ReplyMeaning (G : TS) (F : List Fairness) (φ : LTL) (R : ℕ → Prop)
    (req : Request) : Reply → Prop
  | .Finish => BatchReply G F φ R none
  | .Found t => BatchReply G F φ R (some t.start.val) ∨ RecordedPositive G F φ R t.start.val
  | .MissingWitness => req = .Residual ∧ ∃ s, R s ∧ ExistsPath G F φ s
  | .BadWitness => ∃ t, req = .Replay t
  | .Stopped | .Internal => True

theorem step_sound (ans : Answers inst) (hg : GraphOk g)
    (hc : ClassesOk fair (states g) g.dst.length) (hf : FormulaOk f g.dst.length)
    (rg : RepresentsGraph g {G with initial := R}) (rf : RepresentsFairness g fair F)
    (d : Denotes g f f.root.val (.not φ)) {req : Request} {r : Reply}
    (h : kernel.star_step.step inst g fair f lim p req = Result.ok (r,q)) :
    ReplyMeaning G F φ R req r := by
  obtain ⟨r',q',eq,dec⟩ := step_exact ans hg hc hf lim p req
  rw [h] at eq
  cases Result.ok_injective eq
  have neg (he : refute inst g fair f lim p = Result.ok (.Verified, q)) :
      BatchReply G F φ R none :=
    ⟨P, inst, g, fair, f, lim, p, q, ans, rg, rf, d, .inl ⟨rfl, he⟩⟩
  have pos (t : Trace) (he : refute inst g fair f lim p = Result.ok (.Violated t, q)) :
      BatchReply G F φ R (some t.start.val) :=
    ⟨P, inst, g, fair, f, lim, p, q, ans, rg, rf, d, .inr ⟨t, rfl, he⟩⟩
  cases req with
  | Replay t =>
    obtain ⟨b, hb, _, rfl⟩ := dec
    cases b with
    | false => exact ⟨t, rfl⟩
    | true => exact .inr ⟨g, fair, f, t, hg, hc, hf, rg, rf, d, rfl, hb⟩
  | Search =>
    obtain ⟨o, ho, rfl⟩ := dec
    cases o with
    | Verified => exact neg ho
    | Violated t => exact .inl (pos t ho)
    | _ => exact True.intro
  | Residual =>
    obtain ⟨o, ho, rfl⟩ := dec
    cases o with
    | Verified => exact neg ho
    | Violated t => exact ⟨rfl, t.start.val, batch_reply_sound (pos t ho)⟩
    | _ => exact True.intro
end

/-- Graph, fair classes and path formula must correspond on each call.
Rust may supply different root orders and poll states at different steps. -/
def Call (G : TS) (F : List Fairness) (φ : LTL) (roots : List ℕ) (r : Reply) : Prop :=
  ∃ (P : Type) (inst : Poll P) (g : Graph) (fair : alloc.vec.Vec Class)
      (f : Formula) (lim : Limits) (p q : P) (req : Request),
    Answers inst ∧ GraphOk g ∧ ClassesOk fair (states g) g.dst.length ∧
    FormulaOk f g.dst.length ∧ RepresentsGraph g {G with initial := fun s => s ∈ roots} ∧
    RepresentsFairness g fair F ∧ Denotes g f f.root.val (.not φ) ∧
    kernel.star_step.step inst g fair f lim p req = Result.ok (r,q)

variable {G : TS} {F : List Fairness} {φ : LTL} {roots next : List ℕ}
    {before after : ℕ → Bool}

theorem call_sound {r : Reply} (h : Call G F φ roots r) :
    ∃ req, ReplyMeaning G F φ (fun s => s ∈ roots) req r := by
  obtain ⟨P, inst, g, fair, f, lim, p, q, req, ans, hg, hc, hf, rg, rf, d, eq⟩ := h
  exact ⟨req, step_sound ans hg hc hf rg rf d eq⟩

/-- Removing an interior slot swaps in the final entry of the vector. -/
inductive Remove (s : ℕ) : List ℕ → List ℕ → Prop
  | last (xs : List ℕ) : Remove s (xs ++ [s]) xs
  | swap (xs ys : List ℕ) (last : ℕ) :
      Remove s (xs ++ s :: (ys ++ [last])) (xs ++ last :: ys)

theorem remove_perm {s : ℕ} (h : Remove s roots next) : roots.Perm (s :: next) := by
  cases h with
  | last xs => exact List.perm_append_comm
  | swap xs ys t =>
    have h₁ : (ys ++ [t]).Perm (t :: ys) := List.perm_append_comm
    exact ((h₁.cons s).append_left xs).trans List.perm_middle

def mark (labels : ℕ → Bool) (s : ℕ) : ℕ → Bool :=
  fun t => if t = s then true else labels t

/-- Success traces of the driver, with a concrete label update at each hit.
Error replies, including bad or missing witnesses, have no transition. -/
inductive Driver (G : TS) (F : List Fairness) (φ : LTL) :
    List ℕ → (ℕ → Bool) → (ℕ → Bool) → Prop
  | empty (labels : ℕ → Bool) : Driver G F φ [] labels labels
  | finish {roots : List ℕ} {labels : ℕ → Bool}
      (reply : Call G F φ roots .Finish) : Driver G F φ roots labels labels
  | found {roots next : List ℕ} {labels result : ℕ → Bool} {t : Trace}
      (reply : Call G F φ roots (.Found t)) (drop : Remove t.start.val roots next)
      (rest : Driver G F φ next (mark labels t.start.val) result) :
      Driver G F φ roots labels result

/-- Local obligations on the host adapter. Only a successful record
needs to preserve the invariant and remove one chosen root. -/
structure Adapter {B : Type} (ops : kernel.star_step.Batch B)
    (G : TS) (F : List Fairness) (φ : LTL) where
  valid : B → Prop
  roots : B → List ℕ
  labels : B → ℕ → Bool
  empty : ∀ b, valid b → ops.empty b = Result.ok ((roots b).isEmpty)
  query : ∀ b, valid b → roots b ≠ [] → ∃ r c, ops.query b = Result.ok (r,c) ∧
    labels c = labels b ∧
    (r = .Stopped ∨ Call G F φ (roots b) r)
  record : ∀ b c t, valid b → roots b ≠ [] → ops.query b = Result.ok (.Found t,c) →
    ∃ ok d, ops.record c t = Result.ok (ok,d) ∧
      (ok = true → valid d ∧ Remove t.start.val (roots b) (roots d) ∧
        labels d = mark (labels b) t.start.val)

variable {B : Type} {ops : kernel.star_step.Batch B}

theorem run_loop_driver (a : Adapter ops G F φ) (b : B) (hb : a.valid b)
    {z : B} (h : kernel.star_step.run_loop ops b = Result.ok (.Finish,z)) :
    Driver G F φ (a.roots b) (a.labels b) (a.labels z) := by
  unfold kernel.star_step.run_loop at h
  rw [a.empty b hb] at h
  by_cases he : a.roots b = []
  · rw [he] at h ⊢
    simp only [Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    change Result.ok (Reply.Finish,b) = Result.ok (.Finish,z) at h
    cases Result.ok_injective h
    exact .empty _
  have hn : (a.roots b).isEmpty = false := by simp [he]
  obtain ⟨r,c,hq,labels,hc⟩ := a.query b hb he
  simp only [hn, hq, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair, Bool.false_eq_true, ite_false] at h
  cases r with
  | Finish =>
    cases Result.ok_injective h
    rw [labels]
    exact .finish (hc.resolve_left (by intro e; cases e))
  | Found t =>
    obtain ⟨ok,d,hr,post⟩ := a.record b c t hb he hq
    simp only [hr, Aeneas.Std.bind_ok, Aeneas.Std.uncurry_apply_pair] at h
    cases ok with
    | false => cases Result.ok_injective h
    | true =>
      obtain ⟨hd,drop,mark_eq⟩ := post rfl
      have small := (remove_perm drop).length_eq
      have ih := run_loop_driver a d hd h
      rw [mark_eq] at ih
      exact .found (hc.resolve_left (by intro e; cases e)) drop ih
  | _ => cases Result.ok_injective h
termination_by (a.roots b).length
decreasing_by simp only [List.length_cons] at small; omega

theorem run_driver (a : Adapter ops G F φ) {b z : B} (hb : a.valid b)
    (h : kernel.star_step.run ops b = Result.ok (.Finish,z)) :
    Driver G F φ (a.roots b) (a.labels b) (a.labels z) :=
  run_loop_driver a b hb h

/-- Success of the translated loop with a view of the incoming roots,
zeroed labels and final result. -/
def RunRow (G : TS) (F : List Fairness) (φ : LTL) (n : ℕ) (result : ℕ → Bool) : Prop :=
  ∃ (B : Type) (ops : kernel.star_step.Batch B) (a : Adapter ops G F φ) (b z : B),
    a.valid b ∧ a.roots b = List.range n ∧ a.labels b = (fun _ => false) ∧
    kernel.star_step.run ops b = Result.ok (.Finish,z) ∧ a.labels z = result

theorem row_driver {n : ℕ} (h : RunRow G F φ n after) :
    Driver G F φ (List.range n) (fun _ => false) after := by
  obtain ⟨_, _, a, b, _, hb, hr, hl, h, rfl⟩ := h
  rw [← hr, ← hl]
  exact run_driver a hb h

theorem batch_receipt (h : Driver G F φ roots before after) (unique : roots.Nodup)
    (zero : ∀ s ∈ roots, before s = false) :
    BranchStar.Batch G F φ after (fun s => s ∈ roots) ∧ ∀ s, before s = true → after s = true := by
  induction h with
  | empty => exact ⟨.empty (by simp), fun _ h => h⟩
  | finish reply =>
    obtain ⟨_, done⟩ := call_sound reply
    exact ⟨.finish done zero, fun _ h => h⟩
  | @found roots next labels result t reply drop _ ih =>
    have perm := remove_perm drop
    obtain ⟨fresh, nd⟩ := List.nodup_cons.mp (perm.nodup_iff.mp unique)
    have same : (fun s => s ∈ roots ∧ s ≠ t.start.val) = (fun s => s ∈ next) := by
      funext s
      apply propext
      rw [perm.mem_iff, List.mem_cons]
      constructor
      · rintro ⟨h | h, ne⟩
        · exact False.elim (ne h)
        · exact h
      · intro h
        exact ⟨.inr h, fun he => fresh (he ▸ h)⟩
    have nz : ∀ s ∈ next, mark labels t.start.val s = false := by
      intro s hs
      have ne : s ≠ t.start.val := fun he => fresh (he ▸ hs)
      simpa only [mark, ne, ite_false] using zero s (perm.mem_iff.mpr (List.mem_cons.mpr (.inr hs)))
    obtain ⟨batch, keep⟩ := ih nd nz
    obtain ⟨_, hit⟩ := call_sound reply
    refine ⟨.step hit (keep _ (by simp [mark])) (same.symm ▸ batch), ?_⟩
    intro s hs
    exact keep s (by simp [mark, hs])

theorem labels_correct (h : Driver G F φ roots (fun _ => false) after)
    (unique : roots.Nodup) (s : ℕ) (hs : s ∈ roots) :
    after s = true ↔ ExistsPath G F φ s :=
  batch_correct (batch_receipt h unique (fun _ _ => rfl)).1 s hs

theorem batch_table {D : Domain G} {o : Oracle}
    (h : Driver G F φ roots (fun _ => false) (o φ)) (unique : roots.Nodup)
    (domain : ∀ s, D.member s ↔ s ∈ roots) : Table D F o φ := by
  right
  have eq : D.member = (fun s => s ∈ roots) := funext fun s => propext (domain s)
  rw [eq]
  exact (batch_receipt h unique (fun _ _ => rfl)).1

variable {D : Domain G} {o : Oracle}

/-- A complete audit of one shared row, starting with every vertex
unresolved and all labels false in the reference computation. -/
def Gated (D : Domain G) (F : List Fairness) (o : Oracle) (φ : LTL) : Prop :=
  ∃ (shared reference : alloc.vec.Vec Bool) (n : Usize),
    (∀ i, D.member i ↔ i < n.val) ∧
    (∀ i, D.member i → o φ i = shared.val[i]!) ∧
    kernel.shared_step.agrees shared reference n = Result.ok true ∧
    RunRow G F φ n.val (fun i => reference.val[i]!)

theorem driver_row (h : Gated D F o φ) : SharedStar.Row D F o φ := by
  obtain ⟨shared, reference, n, bounds, read, pass, run⟩ := h
  refine ⟨shared, reference, n, bounds, read, pass, ?_⟩
  have dom : D.member = (fun s => s ∈ List.range n.val) :=
    funext fun s => propext ((bounds s).trans List.mem_range.symm)
  rw [dom]
  exact (batch_receipt (row_driver run) List.nodup_range (fun _ _ => rfl)).1

open SharedStar

theorem driver_path {a : BranchStar.Path} (h : PathRowsBy o (Gated D F o) a) :
    PathRows D F o a := by
  induction a with
  | atom => trivial
  | neg a ih | next a ih => exact ih h
  | conj a b ia ib | disj a b ia ib | «until» a b ia ib | release a b ia ib =>
    exact ⟨ia h.1, ib h.2⟩
  | ex a ih => exact ⟨ih h.1, driver_row h.2⟩

theorem driver_state {a : BranchStar.State}
    (h : StateRowsBy o (Gated D F o) a) :
    StateRows D F o a := by
  induction a with
  | atom => trivial
  | neg a ih => exact ih h
  | conj a b ia ib | disj a b ia ib => exact ⟨ia h.1, ib h.2⟩
  | ex a => exact driver_path (a := .ex a) h

theorem driver_label_sound {a : BranchStar.State}
    (h : StateRowsBy o (Gated D F o) a) (s : ℕ) (hs : D.member s) :
    label o a s = true ↔ satisfies G F a s :=
  label_sound (driver_state h) s hs

def DriverFeasible (D : Domain G) (F : List Fairness) (o : Oracle) : Prop :=
  Gated D F o (.const true) ∨
    (F = [] ∧ (∀ u, D.member u → 0 < G.deg u) ∧ ∀ u, D.member u → o (.const true) u = true)

theorem driver_initial_sound {a : BranchStar.State}
    (h : StateRowsBy o (Gated D F o) a) (hf : DriverFeasible D F o) :
    ((∀ s, G.initial s → o (.const true) s = true ∧ label o a s = true) ↔
      ∀ s, G.initial s → (∃ ρ, FairFrom G F s ρ) ∧ satisfies G F a s) ∧
    ((∃ s, G.initial s ∧ o (.const true) s = true ∧ label o a s ≠ true) ↔
      ∃ s, G.initial s ∧ (∃ ρ, FairFrom G F s ρ) ∧ ¬ satisfies G F a s) :=
  initial_sound (driver_state h) (hf.imp_left driver_row)

theorem driver_infeasible_sound {a : BranchStar.State}
    (h : StateRowsBy o (Gated D F o) a) (hf : DriverFeasible D F o) :
    ((∃ s, G.initial s ∧ o (.const true) s ≠ true) ∧
      ¬ ∃ s, G.initial s ∧ o (.const true) s = true ∧ label o a s ≠ true) ↔
    ((∃ s, G.initial s ∧ ¬ ∃ ρ, FairFrom G F s ρ) ∧
      ¬ ∃ s, G.initial s ∧ (∃ ρ, FairFrom G F s ρ) ∧ ¬ satisfies G F a s) :=
  infeasible_sound (driver_state h) (hf.imp_left driver_row)

/-- Compose the translated batch loop, row comparisons and root selection.
The final vectors must represent the evaluator on the initial states. -/
theorem driver_decide_sound {a : BranchStar.State}
    (r : alloc.vec.Vec Usize) (l f : alloc.vec.Vec Bool)
    (bound : kernel.roots.Bounded r l f)
    (h : StateRowsBy o (Gated D F o) a) (hf : DriverFeasible D F o)
    (roots : ∀ s, G.initial s ↔ ∃ i < r.length, nth r i = s)
    (labels : ∀ s, G.initial s → l.val[s]! = label o a s)
    (feasible : ∀ s, G.initial s → f.val[s]! = o (.const true) s) :
    kernel.roots.decide r l f ⦃ ans => kernel.roots.Sound G F a ans ⦄ :=
  kernel.roots.decide_sound r l f bound (state_checked (driver_state h))
    (feasible_checked (hf.imp_left driver_row)) roots labels feasible

end BranchStar.Rust
