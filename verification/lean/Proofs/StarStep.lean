import Proofs.BranchStar

/-!
# Fair CTL* batch decisions in the Rust source

Rust calls the translated step with a graph restricted to the unresolved
roots and the negation of a flattened path query. Each successful reply
refines a BranchStar batch action. The driver below uses a list of roots
in storage order and a label map. Its two removal rules describe the final
slot and interior slot cases of Vec::swap_remove.

The driver model assumes that Rust supplies the represented tables at
each call, implements the indicated list and label operations, and only
returns labels on success. Invocation order, table building, storage,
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
    simp only [h]
    cases b <;> rfl
  | Search =>
    obtain ⟨⟨o,q⟩, h, _⟩ := spec_ok_exists (refute_spec ans g fair f lim p)
    refine ⟨classify false o, q, ?_, o, h, rfl⟩
    unfold kernel.star_step.step
    simp only [h]
    cases o <;> rfl
  | Residual =>
    obtain ⟨⟨o,q⟩, h, _⟩ := spec_ok_exists (refute_spec ans g fair f lim p)
    refine ⟨classify true o, q, ?_, o, h, rfl⟩
    unfold kernel.star_step.step
    simp only [h]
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
  cases eq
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

theorem batch_receipt (h : Driver G F φ roots before after) (unique : roots.Nodup)
    (zero : ∀ s ∈ roots, before s = false) :
    Batch G F φ after (fun s => s ∈ roots) ∧ ∀ s, before s = true → after s = true := by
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

end BranchStar.Rust
