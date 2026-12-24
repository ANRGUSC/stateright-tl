import BranchEmbedding
import Proofs.BranchStar

/-!
The CTL embedding in CTL* on a completed graph, with no fairness classes.
A CTL path is a state sequence. A CTL* path records the outgoing edge at
every instant. The two notions are related in both directions below, without
assuming that adjacent states determine a unique edge.
-/
namespace BranchLink
open BranchCTL
variable {n : Nat}

def row (g : BranchCTL.Graph n) (s : Nat) : List (Fin n) := if h : s < n then g ⟨s,h⟩ else []

def system (g : BranchCTL.Graph n) (roots : Nat → Prop) : Spec.TS where
  initial := roots
  deg s := (row g s).length
  target s k := ((row g s)[k]?.map Fin.val).getD 0

@[simp] theorem row_val (g : BranchCTL.Graph n) (s : Fin n) : row g s.val = g s := by
  simp [row]

def Same (ρ : Nat → Fin n) (σ : Nat → Spec.Step) : Prop :=
  ∀ i, (σ i).1 = (ρ i).val

theorem lift_path (g : BranchCTL.Graph n) (roots : Nat → Prop) (s : Fin n) (ρ : Nat → Fin n)
    (hp : BranchCTL.Path g s ρ) : ∃ σ, BranchStar.FairFrom (system g roots) [] s.val σ ∧ Same ρ σ := by
  have edges (i : Nat) : ∃ k, k < (system g roots).deg (ρ i).val ∧
      (ρ (i+1)).val = (system g roots).target (ρ i).val k := by
    obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp (hp.2 i)
    refine ⟨k, ?_, ?_⟩
    · simpa [system] using hk
    · simp [system, List.getElem?_eq_getElem hk, he]
  refine ⟨fun i => ((ρ i).val, Classical.choose (edges i)), ⟨⟨?_, ?_⟩, ?_⟩, fun _ => rfl⟩
  · exact congrArg Fin.val hp.1
  · exact fun i => Classical.choose_spec (edges i)
  · simp

theorem project_path (g : BranchCTL.Graph n) (roots : Nat → Prop) (s : Fin n) (σ : Nat → Spec.Step)
    (hp : BranchStar.FairFrom (system g roots) [] s.val σ) : ∃ ρ, BranchCTL.Path g s ρ ∧ Same ρ σ := by
  have init : (σ 0).1 = s.val := hp.1.1
  have edge (i : Nat) : ∃ t ∈ row g (σ i).1, (σ (i+1)).1 = t.val := by
    have hk : (σ i).2 < (row g (σ i).1).length := (hp.1.2 i).1
    refine ⟨_, List.getElem_mem hk, ?_⟩
    have ht : (σ (i+1)).1 = (system g roots).target (σ i).1 (σ i).2 := (hp.1.2 i).2
    simpa only [system, List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some] using ht
  have bound (i : Nat) : (σ i).1 < n := by
    cases i with
    | zero => rw [init]; exact s.isLt
    | succ i =>
      obtain ⟨t, _, he⟩ := edge i
      rw [he]
      exact t.isLt
  let ρ := fun i => (⟨(σ i).1, bound i⟩ : Fin n)
  refine ⟨ρ, ⟨Fin.ext init, ?_⟩, fun _ => rfl⟩
  intro i
  obtain ⟨t, ht, he⟩ := edge i
  have eq : ρ (i+1) = t := Fin.ext he
  rw [eq, ← row_val g (ρ i)]
  exact ht

/-- Lift a state formula to a path test at the current source. -/
def atSource : BranchStar.State → BranchStar.Path
  | .atom p => .atom p
  | .neg a => .neg (atSource a)
  | .conj a b => .conj (atSource a) (atSource b)
  | .disj a b => .disj (atSource a) (atSource b)
  | .ex a => .ex a

theorem atSource_spec (G : Spec.TS) (a : BranchStar.State) (σ : Nat → Spec.Step) (i : Nat) :
    BranchStar.meaning G [] (atSource a) σ i ↔ BranchStar.satisfies G [] a (σ i).1 := by
  induction a <;> simp_all only [atSource, BranchStar.meaning, BranchStar.satisfies]

def quant (all : Bool) (p : BranchStar.Path) : BranchStar.State :=
  if all then .neg (.ex (.neg p)) else .ex p

def embed : BranchCTL.Formula n → BranchStar.State
  | .atom v => .atom (fun s => if h : s < n then v ⟨s,h⟩ else false)
  | .neg a => .neg (embed a)
  | .conj a b => .conj (embed a) (embed b)
  | .disj a b => .disj (embed a) (embed b)
  | .next all a => quant all (.next (atSource (embed a)))
  | .until all a b => quant all (.until (atSource (embed a)) (atSource (embed b)))
  | .globally all a => quant all (.release (.atom (fun _ => false)) (atSource (embed a)))

theorem quant_spec (g : BranchCTL.Graph n) (roots : Nat → Prop) (s : Fin n) (all : Bool)
    (test : (Nat → Fin n) → Prop) (p : BranchStar.Path)
    (he : ∀ ρ σ, Same ρ σ → (test ρ ↔ BranchStar.meaning (system g roots) [] p σ 0)) :
    OnPaths g all test s ↔ BranchStar.satisfies (system g roots) [] (quant all p) s.val := by
  cases all with
  | false =>
    constructor
    · rintro ⟨ρ, hp, ht⟩
      obtain ⟨σ, hf, hm⟩ := lift_path g roots s ρ hp
      exact ⟨σ, hf, (he ρ σ hm).mp ht⟩
    · rintro ⟨σ, hf, ht⟩
      obtain ⟨ρ, hp, hm⟩ := project_path g roots s σ hf
      exact ⟨ρ, hp, (he ρ σ hm).mpr ht⟩
  | true =>
    simp only [quant, ite_true, BranchStar.universal, OnPaths]
    constructor
    · intro h σ hf
      obtain ⟨ρ, hp, hm⟩ := project_path g roots s σ hf
      exact (he ρ σ hm).mp (h ρ hp)
    · intro h ρ hp
      obtain ⟨σ, hf, hm⟩ := lift_path g roots s ρ hp
      exact (he ρ σ hm).mpr (h σ hf)

/-- Full structural CTL reduction. It is essential that the path relation
has no fairness filter, even at inner quantifiers. -/
theorem embed_correct (g : BranchCTL.Graph n) (total : Total g) (roots : Nat → Prop) (a : BranchCTL.Formula n)
    (s : Fin n) : BranchCTL.Holds g a s ↔ BranchStar.satisfies (system g roots) [] (embed a) s.val := by
  induction a generalizing s with
  | atom v => simp [BranchCTL.Holds, embed, BranchStar.satisfies]
  | neg a ih => simp only [BranchCTL.Holds, embed, BranchStar.satisfies, ih]
  | conj a b ia ib | disj a b ia ib =>
    simp only [BranchCTL.Holds, embed, BranchStar.satisfies, ia, ib]
  | next all a ih =>
    rw [next_paths g total, embed]
    apply quant_spec
    intro ρ σ hm
    unfold Same at hm
    simp only [BranchStar.meaning, atSource_spec, hm, ih]
  | «until» all a b ia ib =>
    rw [until_paths g total, embed]
    apply quant_spec
    intro ρ σ hm
    unfold Same at hm
    simp [Hit, BranchStar.meaning, atSource_spec, hm, ia, ib]
  | globally all a ih =>
    rw [globally_paths g total, embed]
    apply quant_spec
    intro ρ σ hm
    unfold Same at hm
    simp [BranchStar.meaning, atSource_spec, hm, ih]

/-- Conclusive CTL* reduction transcripts and the verified CTL fixed-point
algorithm agree at each vertex in the supplied domain. -/
theorem labels_agree (g : BranchCTL.Graph n) (total : Total g) (roots : Nat → Prop)
    (D : BranchStar.Domain (system g roots)) (o : BranchStar.Oracle) (a : BranchCTL.Formula n)
    (h : BranchStar.Checked D [] o (embed a)) (s : Fin n) (hs : D.member s.val) :
    BranchCTL.eval g a s = BranchStar.label o (embed a) s.val := by
  exact Bool.eq_iff_iff.mpr (((eval_spec g a s).trans (embed_correct g total roots a s)).trans
    (BranchStar.label_correct h s.val hs).symm)

#print axioms embed_correct
#print axioms labels_agree
end BranchLink
