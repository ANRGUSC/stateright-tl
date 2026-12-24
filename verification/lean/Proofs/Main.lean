import Proofs.Witness
/-!
# The checker is correct

`check` is the Lean translation of `src/temporal/kernel.rs`, the function that
`Graph::check` runs. The definitions these statements rest on are in
`Proofs/Spec.lean`.

* `verified_sound`: `Verified` means every fair run satisfies the formula.
* `violated_genuine`: the trace in `Violated` is a run of the graph, fair, and
  violates the formula.
* `infeasible_sound`: `Infeasible` means that there is no fair run.
* `check_total`: on every input, well-formed or not, the checker returns. It
  neither panics nor runs forever.
* `verified_not_vacuous`: under fairness assumptions, `Verified` also means that
  a fair run exists.
* `invalid_malformed`: `Invalid` is only returned for malformed tables.
* `refute_*` and `feasible_*`: the same for the two halves of `check`.
-/
open Aeneas Aeneas.Std Result Spec

attribute [-simp] List.getElem!_eq_getElem?_getD

namespace kernel.kernel

/-! ## Inside the kernel -/

/-- No fair run of the graph violates the formula. -/
def AllSatisfy (g : Graph) (fair : alloc.vec.Vec Class) (f : Formula) : Prop :=
  ∀ ρ, RunOf g ρ → FairRun g fair ρ → Satisfies g f ρ

theorem search_spec {P : Type _} {inst : Poll P} (ans : Answers inst) (g : Graph)
    (fair : alloc.vec.Vec Class) (f : Formula) (lim : Limits) (poll : P) (hg : GraphOk g)
    (hc : ClassesOk fair (states g) g.dst.length) (hf : FormulaOk f g.dst.length) :
    search inst g fair f lim poll ⦃ a _ => a = Answer.Empty → AllSatisfy g fair f ⦄ := by
  have hsm := hf.small
  have hroot := hf.root
  have hgs := hg.small
  unfold search plain_nodes read_letters eventual_nodes
  simp only []
  step with plain_nodes_loop_spec f.nodes (alloc.vec.Vec.new Bool) 0#usize hf.nodes rfl (by simp)
    (fun j hj => by simp at hj) as ⟨plain, hplain⟩
  step as ⟨pool, hpool, hpool0⟩
  have hE : g.dst.len.val = g.dst.length := by simp
  step with read_letters_loop_spec ans f plain g.dst.len pool poll (alloc.vec.Vec.new Usize) 0#usize
    (by rw [hE]; exact hf) hplain hpool rfl (by simp) (by rw [hE]; exact hg.edges)
    ⟨fun a ha => by omega, fun e he => by simp at he⟩ as ⟨o, letters, poll1, h1⟩
  cases o with
  | none => simp
  | some letter =>
    obtain ⟨l1, l2⟩ := h1 letter rfl
    rw [hE] at l1 l2
    simp only []
    step as ⟨z, z1, z2⟩
    have hzl : z.length = f.nodes.length := by rw [z2]; simp
    have hz : ∀ i, dig z i = 0 := by
      intro i; rw [dig, z1, Vec.getElem!_replicate]; split <;> rfl
    step with want_spec z f.root false (by omega) (fun i _ => by rw [hz]; omega) as ⟨b, set, s1, s2, s3⟩
    step with number_spec pool set hpool as ⟨o1, sets, n1⟩
    cases o1 with
    | none => simp
    | some q =>
      obtain ⟨q1, q2⟩ := n1.2.2 q rfl
      simp only []
      step with eventual_nodes_loop_spec f.nodes (alloc.vec.Vec.new Bool) 0#usize rfl (by simp)
        (fun j hj => by simp at hj) as ⟨ev, hev⟩
      step as ⟨cases_, c1, c2, c3⟩
      step as ⟨first, f1, f2⟩
      step as ⟨n, hn⟩
      step as ⟨pairs, p1, p2, p3⟩
      have hcap : ∀ x : Usize, capped x ⦃ y => y.val ≤ 4000000000 ⦄ := by
        intro x; unfold capped; split <;> simp <;> scalar_tac
      step with hcap lim.nodes as ⟨m1, hm1⟩
      step with hcap lim.edges as ⟨m2, hm2⟩
      have hfirst : first.length = 1 := f2
      have hfirst0 : nth first 0 = 0 := by rw [nth, f1]; rfl
      have hsets : SetsOk f.nodes.length sets :=
        n1.all (Q := fun v => v.length = f.nodes.length ∧ Codes v) (fun i hi => by omega) ⟨by omega, s2⟩
      -- the empty tableau and product are fine
      have st : Setting g f ⟨ev, letters, letter, sets, cases_, first, alloc.vec.Vec.new Leaf⟩ := by
        refine ⟨hg, hf, ⟨n1.1, hsets, l2.all, fun k hk => absurd hk (Nat.not_lt_zero _), c1, by simp only []; omega,
          by simp only []; rw [c2]; exact hfirst0, ?_, ?_, ?_, ?_⟩, l2, l1, hev⟩ <;>
          intro c hc <;> simp only [] at hc <;> omega
      have pk : ProdOk g ⟨ev, letters, letter, sets, cases_, first, alloc.vec.Vec.new Leaf⟩
          ⟨pairs, alloc.vec.Vec.new Usize, alloc.vec.Vec.new Usize, first, alloc.vec.Vec.new Usize,
            alloc.vec.Vec.new Usize, alloc.vec.Vec.new Usize⟩ := by
        have none_ : ∀ {k : ℕ} {Q : Prop}, k < (alloc.vec.Vec.new Usize).length → Q :=
          fun h => absurd h (Nat.not_lt_zero _)
        refine ⟨p1, ?_, ?_, ?_, Nat.zero_le _, rfl, rfl, fun u hu => ?_, fun u hu => ?_, fun k hk => none_ hk,
          fun k hk => none_ hk, fun k hk => none_ hk⟩
        · simp only [size, p2]; rfl
        · simp only [size, p2]; rfl
        · simp only [size, p2]; omega
        · simp only [size, p2] at hu; omega
        · simp only [size, p2] at hu; omega
      step with explore_spec ans _ _ q { nodes := m1, edges := m2 } poll1 st pk hm1 hm2 q1 hfirst hfirst0 rfl
        (by simp only [size, p2]) as ⟨r, t, p, poll2, h2⟩
      split
      · obtain ⟨cl, hset⟩ := h2 (by assumption)
        have ar : Arena g fair f.nodes t p := ⟨hc, cl.ok, cl.rows, cl.setting.tab.leaves, cl.setting.eventual.length, hsm⟩
        step with accepting_spec ans ar poll2 as ⟨c, poll3, h3, h4⟩
        cases c with
        | Empty =>
          simp only [WP.spec_ok, WP.uncurry', forall_const]
          intro ρ run hfair
          by_contra hbad
          have sem := truth_sem (nodes := f.nodes.val) (atomsAlong g f ρ) hf.nodes
          have hq : Compat t.sets.items.val[q.val]! (fun n => truth f.nodes.val (atomsAlong g f ρ) n 0) := by
            rw [hset]
            show Compat sets.items.val[q.val]! _
            rw [q2]
            refine (s3 _ (fun i _ => ⟨fun h => by rw [hz] at h; omega, fun h => by rw [hz] at h; omega⟩) ?_).2
            simp only [Bool.false_eq_true, iff_false]; exact hbad
          obtain ⟨u, x, hux⟩ := exists_follows cl run sem hq
          exact h3 rfl u x (hux.persistent cl sem hfair)
        | Found u active label =>
          obtain ⟨w1, w2, w3, _⟩ := h4
          simp only []
          step with witness_spec ans hg ar cl.tree w2 w3 u w1 poll3 as ⟨o2, poll4⟩
          cases o2 <;> simp
        | Stopped => simp
        | Stuck => simp
      · simp

/-- What each outcome of `refute` establishes. -/
def Meaning (g : Graph) (fair : alloc.vec.Vec Class) (f : Formula) : Outcome → Prop
  | .Verified => GraphOk g ∧ ClassesOk fair (states g) g.dst.length ∧ FormulaOk f g.dst.length ∧ AllSatisfy g fair f
  | .Violated t => GraphOk g ∧ ClassesOk fair (states g) g.dst.length ∧ FormulaOk f g.dst.length ∧
      IsLasso g t ∧ FairRun g fair (runOf t) ∧ ¬ Satisfies g f (runOf t)
  | .Infeasible => False
  | .Invalid => ¬ (GraphOk g ∧ ClassesOk fair (states g) g.dst.length ∧ FormulaOk f g.dst.length)
  | .Stopped | .Internal => GraphOk g ∧ ClassesOk fair (states g) g.dst.length ∧ FormulaOk f g.dst.length

theorem refute_spec {P : Type _} {inst : Poll P} (ans : Answers inst) (g : Graph)
    (fair : alloc.vec.Vec Class) (f : Formula) (lim : Limits) (poll : P) :
    refute inst g fair f lim poll ⦃ o _ => Meaning g fair f o ⦄ := by
  unfold refute
  step as ⟨b, hb⟩
  split
  · have hg := hb.mp (by assumption)
    have h1 := hg.rows.length
    step as ⟨n, hn⟩
    have hn' : n.val = states g := by rw [hn]; simp [states]
    step as ⟨b1, hb1⟩
    rw [hn'] at hb1
    have hE : g.dst.len.val = g.dst.length := by simp
    rw [hE] at hb1
    split
    · have hc := hb1.mp (by assumption)
      step as ⟨b2, hb2⟩
      rw [hE] at hb2
      split
      · have hf := hb2.mp (by assumption)
        step with search_spec ans g fair f lim poll hg hc hf as ⟨a, poll1, ha⟩
        cases a with
        | Empty => simp only [WP.spec_ok, WP.uncurry', Meaning]; exact ⟨hg, hc, hf, ha rfl⟩
        | Found t =>
          simp only []
          step with refutes_spec g fair f t hg hc hf as ⟨r, h2, _⟩
          split
          · obtain ⟨a1, a2, a3⟩ := h2 (by assumption)
            simp only [WP.spec_ok, WP.uncurry', Meaning]
            exact ⟨hg, hc, hf, a1, a2, a3⟩
          · simp only [WP.spec_ok, WP.uncurry', Meaning]; exact ⟨hg, hc, hf⟩
        | Stopped => simp only [WP.spec_ok, WP.uncurry', Meaning]; exact ⟨hg, hc, hf⟩
        | Stuck => simp only [WP.spec_ok, WP.uncurry', Meaning]; exact ⟨hg, hc, hf⟩
      · simp only [WP.spec_ok, WP.uncurry', Meaning]
        exact fun h => absurd (hb2.mpr h.2.2) (by assumption)
    · simp only [WP.spec_ok, WP.uncurry', Meaning]
      exact fun h => absurd (hb1.mpr h.2.1) (by assumption)
  · simp only [WP.spec_ok, WP.uncurry', Meaning]
    exact fun h => absurd (hb.mpr h.1) (by assumption)

/-- What each outcome of `check` establishes. -/
def CheckMeaning (g : Graph) (fair : alloc.vec.Vec Class) (f : Formula) : Outcome → Prop
  | .Verified => GraphOk g ∧ ClassesOk fair (states g) g.dst.length ∧ FormulaOk f g.dst.length ∧
      AllSatisfy g fair f ∧ (0 < fair.length → ∃ ρ, RunOf g ρ ∧ FairRun g fair ρ)
  | .Violated t => GraphOk g ∧ ClassesOk fair (states g) g.dst.length ∧ FormulaOk f g.dst.length ∧
      IsLasso g t ∧ FairRun g fair (runOf t) ∧ ¬ Satisfies g f (runOf t)
  | .Infeasible => GraphOk g ∧ ClassesOk fair (states g) g.dst.length ∧ ∀ ρ, RunOf g ρ → ¬ FairRun g fair ρ
  | .Invalid => ¬ (GraphOk g ∧ ClassesOk fair (states g) g.dst.length ∧ FormulaOk f g.dst.length)
  | .Stopped | .Internal => True

/-- The formula that is false everywhere. A violation of it is any fair run. -/
theorem false_unsat {g : Graph} {nodes : alloc.vec.Vec Node} (h : nodes.val = [Node.Const false])
    {atoms : alloc.vec.Vec (alloc.vec.Vec Bool)} {ρ : ℕ → Step} : ¬ Satisfies g ⟨nodes, 0#usize, atoms⟩ ρ := by
  unfold Satisfies
  rw [truth]
  simp [h]

/-- What each outcome of `feasible` establishes. -/
def FeasibleMeaning (g : Graph) (fair : alloc.vec.Vec Class) : Outcome → Prop
  | .Verified => False
  | .Violated t => GraphOk g ∧ IsLasso g t ∧ FairRun g fair (runOf t)
  | .Infeasible => GraphOk g ∧ ClassesOk fair (states g) g.dst.length ∧ ∀ ρ, RunOf g ρ → ¬ FairRun g fair ρ
  | .Invalid => ¬ (GraphOk g ∧ ClassesOk fair (states g) g.dst.length)
  | _ => True

theorem feasible_spec {P : Type _} {inst : Poll P} (ans : Answers inst) (g : Graph)
    (fair : alloc.vec.Vec Class) (lim : Limits) (poll : P) :
    feasible inst g fair lim poll ⦃ o _ => FeasibleMeaning g fair o ⦄ := by
  unfold feasible FeasibleMeaning
  step as ⟨nodes, h1, h2⟩
  have hn : nodes.val = [Node.Const false] := by rw [h1]; rfl
  have hl : nodes.length = 1 := h2
  have hf : FormulaOk ⟨nodes, 0#usize, alloc.vec.Vec.new (alloc.vec.Vec Bool)⟩ g.dst.length := by
    refine ⟨by simp only [hl]; simp, by simp only [hl]; omega, fun i hi => ?_, fun a ha => absurd ha (Nat.not_lt_zero _)⟩
    simp only [hl] at hi
    rw [show i = 0 by omega]; simp only [hn]; trivial
  step with refute_spec ans g fair ⟨nodes, 0#usize, alloc.vec.Vec.new (alloc.vec.Vec Bool)⟩ lim poll as ⟨o, poll1, ho⟩
  cases o with
  | Verified =>
    obtain ⟨a1, a2, _, a4⟩ := ho
    simp only [WP.spec_ok, WP.uncurry']
    exact ⟨a1, a2, fun ρ r1 r2 => false_unsat hn (a4 ρ r1 r2)⟩
  | Violated t => simp only [WP.spec_ok, WP.uncurry']; exact ⟨ho.1, ho.2.2.2.1, ho.2.2.2.2.1⟩
  | Infeasible => exact ho.elim
  | Invalid => simp only [WP.spec_ok, WP.uncurry']; exact fun h => ho ⟨h.1, h.2, hf⟩
  | Stopped => simp
  | Internal => simp

theorem check_spec {P : Type _} {inst : Poll P} (ans : Answers inst) (g : Graph)
    (fair : alloc.vec.Vec Class) (f : Formula) (lim : Limits) (poll : P) :
    check inst g fair f lim poll ⦃ o _ => CheckMeaning g fair f o ⦄ := by
  have direct : ∀ poll, (0 < fair.length → ∃ ρ, RunOf g ρ ∧ FairRun g fair ρ) →
      refute inst g fair f lim poll ⦃ o _ => CheckMeaning g fair f o ⦄ := by
    intro poll hex
    refine WP.spec_mono (refute_spec ans g fair f lim poll) ?_
    rintro ⟨o, p'⟩ ho
    cases o with
    | Verified => exact ⟨ho.1, ho.2.1, ho.2.2.1, ho.2.2.2, hex⟩
    | Violated t => exact ho
    | Infeasible => exact ho.elim
    | Invalid => exact ho
    | Stopped => trivial
    | Internal => trivial
  unfold check
  simp only []
  split
  · step with feasible_spec ans g fair ⟨CAP, CAP⟩ poll as ⟨o, poll1, ho⟩
    cases o with
    | Verified => exact ho.elim
    | Violated t => exact direct poll1 (fun _ => ⟨runOf t, ho.2.1.run, ho.2.2⟩)
    | Infeasible => simp only [WP.spec_ok, WP.uncurry']; exact ho
    | Invalid => simp only [WP.spec_ok, WP.uncurry']; exact fun h => ho ⟨h.1, h.2.1⟩
    | Stopped => simp [CheckMeaning]
    | Internal => simp [CheckMeaning]
  · exact direct poll (fun h => absurd h (by scalar_tac))

/-! ## In terms of the specification -/

theorem spec_ok_exists {α : Type _} {m : Result α} {Q : α → Prop} (h : m ⦃ x => Q x ⦄) :
    ∃ x, m = Result.ok x ∧ Q x := by
  cases m with
  | ret r => exact ⟨r, rfl, by simpa using h⟩
  | vis i k => simp at h
  | div => simp at h

/-- What an answer means, whatever it was asked with. -/
theorem check_meaning {P : Type _} {inst : Poll P} (ans : Answers inst) {g : Graph}
    {fair : alloc.vec.Vec Class} {f : Formula} {lim : Limits} {poll poll' : P} {o : Outcome}
    (h : check inst g fair f lim poll = Result.ok (o, poll')) : CheckMeaning g fair f o := by
  have := check_spec ans g fair f lim poll
  rw [h] at this
  simpa [WP.uncurry'] using this

section
variable {g : Graph} {G : TS} (ok : GraphOk g) (rg : RepresentsGraph g G)
include ok rg

theorem runOf_iff (ρ : ℕ → Step) : RunOf g ρ ↔ Run G ρ := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(rg.initial _).mpr h1, fun i => ?_⟩
    obtain ⟨a, b⟩ := h2 i
    exact ⟨by rw [rg.deg _ a.1]; exact a.2, by rw [b, rg.target _ a]⟩
  · rintro ⟨h1, h2⟩
    have h1' := (rg.initial _).mp h1
    have key : ∀ i, (ρ i).1 < states g ∧ IsStep g (ρ i) := by
      intro i
      induction i with
      | zero =>
        have := start_lt ok h1'
        exact ⟨this, this, by have := (h2 0).1; rwa [rg.deg _ (start_lt ok h1')] at this⟩
      | succ i ih =>
        have hs : (ρ (i + 1)).1 < states g := by
          rw [(h2 i).2, rg.target _ ih.2]; exact ok.rows.target _ (ok.edge_lt ih.2)
        exact ⟨hs, hs, by have := (h2 (i + 1)).1; rwa [rg.deg _ hs] at this⟩
    exact ⟨h1', fun i => ⟨(key i).2, by rw [(h2 i).2, rg.target _ (key i).2]⟩⟩

theorem leads_of_walk {l : List Step} {s t : ℕ} (h : Walk g s l t) : Leads G s l t := by
  induction l generalizing s with
  | nil => exact h
  | cons x l ih =>
    obtain ⟨h1, h2, h3⟩ := h
    subst h1
    refine ⟨rfl, by rw [rg.deg _ h2.1]; exact h2.2, ?_⟩
    rw [rg.target x h2]; exact ih h3

theorem lasso_of {t : Trace} (h : IsLasso g t) :
    ValidLasso G t.start.val (steps t.prefix) (steps t.cycle) := by
  obtain ⟨h1, h2, e, h3, h4⟩ := h
  refine ⟨(rg.initial _).mpr h1, ?_, e, leads_of_walk ok rg h3, leads_of_walk ok rg h4⟩
  intro hn
  have := congrArg List.length hn
  rw [steps_length, List.length_nil] at this; omega

end

theorem fair_iff {g : Graph} {c : Class} {F : Fairness} (r : RepresentsClass g c F) {ρ : ℕ → Step}
    (hs : ∀ i, IsStep g (ρ i)) : Fair (classOf g c) ρ ↔ Fair F ρ := by
  unfold Fair classOf
  have e : (fun i => F.enabled (ρ i).1) = fun i => bit c.enabled (ρ i).1 := by
    funext i; exact propext (r.enabled _ (hs i).1)
  have t : (fun i => F.taken (ρ i)) = fun i => bit c.taken (edgeOf g (ρ i)) := by
    funext i; exact propext (r.taken _ (hs i))
  rw [r.strong, e, t]

theorem fairRun_iff {g : Graph} {fair : alloc.vec.Vec Class} {F : List Fairness}
    (r : RepresentsFairness g fair F) {ρ : ℕ → Step} (hs : ∀ i, IsStep g (ρ i)) :
    FairRun g fair ρ ↔ ∀ c ∈ F, Fair c ρ := by
  have hlen := List.Forall₂.length_eq r
  have hget := List.forall₂_iff_get.mp r
  constructor
  · intro h c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    have hi' : i < fair.val.length := by omega
    have h1 := hget.2 i hi' hi
    have h2 := h i hi'
    rw [getElem!_pos fair.val i hi'] at h2
    exact (fair_iff h1 hs).mp h2
  · intro h i hi
    have hi' : i < F.length := by rw [← hlen]; exact hi
    have h1 := hget.2 i hi hi'
    rw [getElem!_pos fair.val i hi]
    exact (fair_iff h1 hs).mpr (h _ (List.getElem_mem hi'))

theorem satisfies_iff {g : Graph} {f : Formula} (hf : FormulaOk f g.dst.length) {φ : LTL}
    (d : Denotes g f f.root.val φ) {ρ : ℕ → Step} (hs : ∀ i, IsStep g (ρ i)) :
    Satisfies g f ρ ↔ Holds ρ φ 0 :=
  denotes_iff (truth_sem _ hf.nodes) hs d 0

section
variable {P : Type _} {inst : Poll P} {g : Graph} {fair : alloc.vec.Vec Class} {f : Formula}
  {lim : Limits} {poll poll' : P} {G : TS} {F : List Fairness} {φ : LTL}

/-- **If the checker returns `Verified`, every fair execution satisfies the formula.** -/
theorem verified_sound (ans : Answers inst)
    (h : check inst g fair f lim poll = Result.ok (Outcome.Verified, poll'))
    (rg : RepresentsGraph g G) (rF : RepresentsFairness g fair F) (rφ : Denotes g f f.root.val φ) :
    ∀ ρ, Run G ρ → (∀ c ∈ F, Fair c ρ) → Holds ρ φ 0 := by
  obtain ⟨hg, _, hf, hall, _⟩ := check_meaning ans h
  intro ρ run hfair
  have run' := (runOf_iff hg rg ρ).mpr run
  have hs := fun i => (run'.2 i).1
  exact (satisfies_iff hf rφ hs).mp (hall ρ run' ((fairRun_iff rF hs).mpr hfair))

/-- **If the checker returns `Violated t`, then `t` is a genuine fair execution
that violates the formula.** The trace is an initial path followed by a nonempty
closed cycle, and the run that repeats the cycle forever is a run of the system,
is fair, and does not satisfy the formula. -/
theorem violated_genuine (ans : Answers inst) {t : Trace}
    (h : check inst g fair f lim poll = Result.ok (Outcome.Violated t, poll'))
    (rg : RepresentsGraph g G) (rF : RepresentsFairness g fair F) (rφ : Denotes g f f.root.val φ) :
    ValidLasso G t.start.val (steps t.prefix) (steps t.cycle) ∧
    Run G (unroll (steps t.prefix) (steps t.cycle)) ∧
    (∀ c ∈ F, Fair c (unroll (steps t.prefix) (steps t.cycle))) ∧
    ¬ Holds (unroll (steps t.prefix) (steps t.cycle)) φ 0 := by
  obtain ⟨hg, _, hf, hl, hfair, hbad⟩ := check_meaning ans h
  have run := hl.run
  have hs := fun i => (run.2 i).1
  exact ⟨lasso_of hg rg hl, (runOf_iff hg rg _).mp run, (fairRun_iff rF hs).mp hfair,
    fun hh => hbad ((satisfies_iff hf rφ hs).mpr hh)⟩

/-- `Infeasible` means that no execution is fair. -/
theorem infeasible_sound (ans : Answers inst)
    (h : check inst g fair f lim poll = Result.ok (Outcome.Infeasible, poll'))
    (rg : RepresentsGraph g G) (rF : RepresentsFairness g fair F) :
    ∀ ρ, Run G ρ → ¬ ∀ c ∈ F, Fair c ρ := by
  obtain ⟨hg, _, hno⟩ := check_meaning ans h
  intro ρ run hfair
  have run' := (runOf_iff hg rg ρ).mpr run
  exact hno ρ run' ((fairRun_iff rF (fun i => (run'.2 i).1)).mpr hfair)

/-- `Verified` under fairness assumptions is never vacuous. -/
theorem verified_not_vacuous (ans : Answers inst)
    (h : check inst g fair f lim poll = Result.ok (Outcome.Verified, poll'))
    (rg : RepresentsGraph g G) (rF : RepresentsFairness g fair F) (hF : F ≠ []) :
    ∃ ρ, Run G ρ ∧ ∀ c ∈ F, Fair c ρ := by
  obtain ⟨hg, _, _, _, hex⟩ := check_meaning ans h
  have hl : 0 < fair.length := by
    have := List.Forall₂.length_eq rF
    have h2 : 0 < F.length := List.length_pos_iff.mpr hF
    show 0 < fair.val.length; omega
  obtain ⟨ρ, h1, h2⟩ := hex hl
  exact ⟨ρ, (runOf_iff hg rg ρ).mp h1, (fairRun_iff rF (fun i => (h1.2 i).1)).mp h2⟩

/-- The checker returns on every input. It does not panic, overflow, index out of
bounds or run forever. -/
theorem check_total (ans : Answers inst) (g : Graph) (fair : alloc.vec.Vec Class) (f : Formula)
    (lim : Limits) (poll : P) : ∃ o poll', check inst g fair f lim poll = Result.ok (o, poll') := by
  obtain ⟨⟨o, p'⟩, h, _⟩ := spec_ok_exists (check_spec ans g fair f lim poll)
  exact ⟨o, p', h⟩

/-- `Invalid` is only returned for malformed tables. -/
theorem invalid_malformed (ans : Answers inst)
    (h : check inst g fair f lim poll = Result.ok (Outcome.Invalid, poll')) :
    ¬ (GraphOk g ∧ ClassesOk fair (states g) g.dst.length ∧ FormulaOk f g.dst.length) :=
  check_meaning ans h

/-! ### The two halves of `check`

`Assuming::check` and the fair progress checks call `feasible` once and then
`refute`, so the same facts are stated for these. -/

theorem refute_meaning (ans : Answers inst) {o : Outcome}
    (h : refute inst g fair f lim poll = Result.ok (o, poll')) : Meaning g fair f o := by
  have := refute_spec ans g fair f lim poll
  rw [h] at this
  simpa [WP.uncurry'] using this

/-- If `refute` returns `Verified`, every fair execution satisfies the formula.
Whether there is one is not reported. -/
theorem refute_verified_sound (ans : Answers inst)
    (h : refute inst g fair f lim poll = Result.ok (Outcome.Verified, poll'))
    (rg : RepresentsGraph g G) (rF : RepresentsFairness g fair F) (rφ : Denotes g f f.root.val φ) :
    ∀ ρ, Run G ρ → (∀ c ∈ F, Fair c ρ) → Holds ρ φ 0 := by
  obtain ⟨hg, _, hf, hall⟩ := refute_meaning ans h
  intro ρ run hfair
  have run' := (runOf_iff hg rg ρ).mpr run
  have hs := fun i => (run'.2 i).1
  exact (satisfies_iff hf rφ hs).mp (hall ρ run' ((fairRun_iff rF hs).mpr hfair))

/-- If `refute` returns `Violated t`, then `t` is a genuine fair execution that
violates the formula. -/
theorem refute_violated_genuine (ans : Answers inst) {t : Trace}
    (h : refute inst g fair f lim poll = Result.ok (Outcome.Violated t, poll'))
    (rg : RepresentsGraph g G) (rF : RepresentsFairness g fair F) (rφ : Denotes g f f.root.val φ) :
    ValidLasso G t.start.val (steps t.prefix) (steps t.cycle) ∧
    Run G (unroll (steps t.prefix) (steps t.cycle)) ∧
    (∀ c ∈ F, Fair c (unroll (steps t.prefix) (steps t.cycle))) ∧
    ¬ Holds (unroll (steps t.prefix) (steps t.cycle)) φ 0 := by
  obtain ⟨hg, _, hf, hl, hfair, hbad⟩ := refute_meaning ans h
  have run := hl.run
  have hs := fun i => (run.2 i).1
  exact ⟨lasso_of hg rg hl, (runOf_iff hg rg _).mp run, (fairRun_iff rF hs).mp hfair,
    fun hh => hbad ((satisfies_iff hf rφ hs).mpr hh)⟩

theorem feasible_meaning (ans : Answers inst) {o : Outcome}
    (h : feasible inst g fair lim poll = Result.ok (o, poll')) : FeasibleMeaning g fair o := by
  have := feasible_spec ans g fair lim poll
  rw [h] at this
  simpa [WP.uncurry'] using this

/-- If `feasible` returns `Infeasible`, no execution is fair. -/
theorem feasible_infeasible_sound (ans : Answers inst)
    (h : feasible inst g fair lim poll = Result.ok (Outcome.Infeasible, poll'))
    (rg : RepresentsGraph g G) (rF : RepresentsFairness g fair F) :
    ∀ ρ, Run G ρ → ¬ ∀ c ∈ F, Fair c ρ := by
  obtain ⟨hg, _, hno⟩ := feasible_meaning ans h
  intro ρ run hfair
  have run' := (runOf_iff hg rg ρ).mpr run
  exact hno ρ run' ((fairRun_iff rF (fun i => (run'.2 i).1)).mpr hfair)

/-- If `feasible` returns `Violated t`, then `t` is itself a fair execution. -/
theorem feasible_witness_sound (ans : Answers inst) {t : Trace}
    (h : feasible inst g fair lim poll = Result.ok (Outcome.Violated t, poll'))
    (rg : RepresentsGraph g G) (rF : RepresentsFairness g fair F) :
    ValidLasso G t.start.val (steps t.prefix) (steps t.cycle) ∧
    Run G (unroll (steps t.prefix) (steps t.cycle)) ∧
    ∀ c ∈ F, Fair c (unroll (steps t.prefix) (steps t.cycle)) := by
  obtain ⟨hg, hl, hfair⟩ := feasible_meaning ans h
  exact ⟨lasso_of hg rg hl, (runOf_iff hg rg _).mp hl.run,
    (fairRun_iff rF (fun i => (hl.run.2 i).1)).mp hfair⟩

end
end kernel.kernel
