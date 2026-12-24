import BranchCTL

/-!
Rewrite the local CTL operators in terms of quantification over infinite
state sequences, for embedding in CTL* without fairness. A completed graph
is necessary: EX p sees an edge even if its target lies on no infinite run.
-/
namespace BranchCTL
variable {n : Nat}

def OnPaths (g : Graph n) (all : Bool) (test : (Nat → Fin n) → Prop) (s : Fin n) : Prop :=
  if all then ∀ ρ, Path g s ρ → test ρ else ∃ ρ, Path g s ρ ∧ test ρ

private theorem extend_edge (g : Graph n) (total : Total g) {s t : Fin n}
    (edge : t ∈ g s) : ∃ ρ, Path g s ρ ∧ ρ 1 = t := by
  let walk : Nat → Fin n := Nat.rec t (fun _ u => Classical.choose (total u))
  let ρ : Nat → Fin n := fun k => match k with
    | 0 => s
    | i+1 => walk i
  refine ⟨ρ, ⟨rfl, ?_⟩, rfl⟩
  intro i
  cases i with
  | zero => exact edge
  | succ i => exact Classical.choose_spec (total (walk i))

theorem next_paths (g : Graph n) (total : Total g) (all : Bool) (a : Formula n) (s : Fin n) :
    Holds g (.next all a) s ↔ OnPaths g all (fun ρ => Holds g a (ρ 1)) s := by
  have edge {ρ : Nat → Fin n} (hp : Path g s ρ) : ρ 1 ∈ g s := by
    simpa [hp.1] using hp.2 0
  cases all <;> simp only [Holds, Pre, OnPaths, Bool.false_eq_true, ite_false, ite_true]
  · constructor
    · rintro ⟨t, ht, ha⟩
      obtain ⟨ρ, hp, he⟩ := extend_edge g total ht
      exact ⟨ρ, hp, he.symm ▸ ha⟩
    · rintro ⟨ρ, hp, ha⟩
      exact ⟨ρ 1, edge hp, ha⟩
  · constructor
    · exact fun h ρ hp => h _ (edge hp)
    · intro h t ht
      obtain ⟨ρ, hp, he⟩ := extend_edge g total ht
      exact he ▸ h ρ hp

theorem until_paths (g : Graph n) (total : Total g) (all : Bool)
    (a b : Formula n) (s : Fin n) :
    Holds g (.until all a b) s ↔ OnPaths g all (Hit (Holds g a) (Holds g b)) s := by
  cases all
  · exact eu_path g total _ _ s
  · exact au_path g total _ _ s

theorem globally_paths (g : Graph n) (total : Total g) (all : Bool)
    (a : Formula n) (s : Fin n) :
    Holds g (.globally all a) s ↔ OnPaths g all (fun ρ => ∀ i, Holds g a (ρ i)) s := by
  cases all
  · exact eg_path g total a s
  · exact ag_path g total a s

#print axioms next_paths
#print axioms until_paths
#print axioms globally_paths
end BranchCTL
